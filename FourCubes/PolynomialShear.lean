module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace IntegerBoxSieve

open MvPolynomial

/-- Replace each free coordinate by itself plus a fixed multiple of the
distinguished coordinate. The inverse uses the negated multiples. -/
noncomputable def shearEquiv {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin (n+1)) R :=
  AlgEquiv.ofAlgHom
    (aeval (Fin.cases (X 0) (fun i => X i.succ + C (c i) * X 0)))
    (aeval (Fin.cases (X 0) (fun i => X i.succ - C (c i) * X 0)))
    (by ext i; cases i using Fin.cases <;> simp)
    (by ext i; cases i using Fin.cases <;> simp)

@[simp] theorem shearEquiv_X_zero {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    shearEquiv c (X 0) = X 0 := by simp [shearEquiv]

@[simp] theorem shearEquiv_X_succ {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    shearEquiv c (X i.succ) = X i.succ + C (c i) * X 0 := by simp [shearEquiv]

/-- First apply the shear, then treat its distinguished coordinate as
the univariate variable. -/
noncomputable def shearedPolynomial {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (shearEquiv c).trans (finSuccEquiv R n)

private theorem coeff_prod {A ι : Type*} [CommSemiring A] (s : Finset ι)
    (f : ι → Polynomial A) (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le
        (h a (Finset.mem_insert_self _ _))
        ((Polynomial.natDegree_prod_le _ _).trans
          (Finset.sum_le_sum (fun i hi => h i (Finset.mem_insert_of_mem hi)))),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- The degree in the distinguished variable is at most the total
degree. Its coefficient in that degree is the top homogeneous part
evaluated in the direction given by the shear. -/
theorem shearedPolynomial_top_coeff {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) :
    (shearedPolynomial c f).natDegree ≤ f.totalDegree ∧
    (shearedPolynomial c f).coeff f.totalDegree =
      C ((homogeneousComponent f.totalDegree f).eval (Fin.cases 1 c)) := by
  classical
  let S := shearedPolynomial c
  let L (i : Fin (n+1)) := S (X i)
  let v : Fin (n+1) → R := Fin.cases 1 c
  have hSC (a : R) : S (C a) = Polynomial.C (C a) := by
    simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using S.commutes a
  have hL (i : Fin (n+1)) : (L i).natDegree ≤ 1 ∧ (L i).coeff 1 = C (v i) := by
    cases i using Fin.cases with
    | zero =>
      simpa [L,S,v,shearedPolynomial,finSuccEquiv_X_zero] using
        (show (Polynomial.X : Polynomial (MvPolynomial (Fin n) R)).natDegree ≤ 1 from
          Polynomial.natDegree_X_le)
    | succ i =>
      have hl : L i.succ = Polynomial.C (X i) + Polynomial.C (C (c i)) * Polynomial.X := by
        simp only [L,S,shearedPolynomial,AlgEquiv.trans_apply,shearEquiv_X_succ,map_add,map_mul,
          finSuccEquiv_X_zero,finSuccEquiv_X_succ,finSuccEquiv_apply R n (C (c i)),eval₂Hom_C,RingHom.comp_apply]
      rw [hl]
      constructor
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_mul_le).trans (by simpa using Polynomial.natDegree_X_le)))
      · simp [v, Polynomial.coeff_add, Polynomial.coeff_C]
  have hmon (s : Fin (n+1) →₀ ℕ) (a : R) : S (monomial s a) =
      Polynomial.C (C a) * ∏ i, (L i) ^ s i := by
    simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_pow, map_prod, hSC, L]
  have hdeg (s : Fin (n+1) →₀ ℕ) (a : R) : (S (monomial s a)).natDegree ≤ s.degree := by
    rw [hmon, Finsupp.degree_eq_sum]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ =>
      by simpa using Polynomial.natDegree_pow_le_of_le (s i) (hL i).1)
  have hcoeff (s : Fin (n+1) →₀ ℕ) (a : R) :
      (S (monomial s a)).coeff s.degree = C ((monomial s a).eval v) := by
    rw [hmon, Polynomial.coeff_C_mul, Finsupp.degree_eq_sum, coeff_prod]
    · have hp (i : Fin (n+1)) : ((L i) ^ s i).coeff (s i) = (C (v i)) ^ s i := by
        simpa only [mul_one, (hL i).2] using
          (Polynomial.coeff_pow_of_natDegree_le (m := s i) (hL i).1)
      simp [hp, eval_monomial, Finsupp.prod_pow]
    · exact fun i _ => by simpa using Polynomial.natDegree_pow_le_of_le (s i) (hL i).1
  have hsum : S f = ∑ s ∈ f.support, S (monomial s (f.coeff s)) := by
    conv_lhs => rw [f.as_sum, map_sum]
  have hs (s : Fin (n+1) →₀ ℕ) (h : s ∈ f.support) : s.degree ≤ f.totalDegree :=
    Finset.le_sup (f := Finsupp.degree) h
  change (S f).natDegree ≤ _ ∧ (S f).coeff _ = _
  constructor
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun s h => (hdeg s _).trans (hs s h))
  · rw [hsum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s h
    split_ifs with he
    · simpa only [he] using hcoeff s (f.coeff s)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hdeg s _).trans_lt (lt_of_le_of_ne (hs s h) he))

/-- The shear commutes with reduction of coefficients. -/
theorem shearedPolynomial_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (g : R →+* S) (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) :
    (shearedPolynomial c f).map (map g) = shearedPolynomial (fun i => g (c i)) (map g f) := by
  let φ := (Polynomial.mapRingHom (map g)).comp (shearedPolynomial c).toRingHom
  let ψ := (shearedPolynomial (fun i => g (c i))).toRingHom.comp (map g)
  have he : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ,ψ,shearedPolynomial,shearEquiv,finSuccEquiv_apply]
    · intro i
      cases i using Fin.cases <;>
        simp [φ,ψ,shearedPolynomial,finSuccEquiv_X_zero,finSuccEquiv_X_succ,
          finSuccEquiv_apply R n (C (c _)),finSuccEquiv_apply S n (C (g (c _)))]
  exact RingHom.congr_fun he f

/-- Evaluating the sheared univariate polynomial is evaluation at the
corresponding point in the original coordinates. -/
theorem shearedPolynomial_eval {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) (u : Fin n → R) (t : R) :
    ((shearedPolynomial c f).map (eval u)).eval t =
      f.eval (Fin.cases t (fun i => u i + c i*t)) := by
  let φ := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (eval u)).comp (shearedPolynomial c).toRingHom)
  have he : φ = eval (Fin.cases t (fun i => u i + c i*t)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ,shearedPolynomial,shearEquiv,finSuccEquiv_apply]
    · intro i
      cases i using Fin.cases <;> simp [φ,shearedPolynomial,finSuccEquiv_X_zero,finSuccEquiv_X_succ,
        finSuccEquiv_apply R n (C (c _))]
  exact RingHom.congr_fun he f

private theorem eval_scaled_of_homogeneous {R σ : Type*} [CommSemiring R] [Fintype σ]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) (r : R) (x : σ → R) :
    f.eval (fun i => r * x i) = r^d * f.eval x := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : (∑ i, m i) = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply, ← hf.degree_eq_sum_deg_support hm]
  rw [show (∏ i, (r * x i) ^ m i) = (∏ i, r ^ m i) * ∏ i, x i ^ m i by
    simp only [mul_pow, Finset.prod_mul_distrib], Finset.prod_pow_eq_pow_sum, hd]
  ac_rfl

/-- An integral shear can make the leading coefficient in the new
distinguished variable a nonzero integer. -/
theorem exists_shear_constant_leadingCoeff {n : ℕ}
    (f : MvPolynomial (Fin (n+1)) ℤ) (hf : f ≠ 0) :
    ∃ c : Fin n → ℤ, ∃ a : ℤ, a ≠ 0 ∧ (shearedPolynomial c f).leadingCoeff = C a := by
  classical
  let g := homogeneousComponent f.totalDegree f
  have hg : g ≠ 0 := by
    obtain ⟨m,hm,he⟩ :=
      Finset.sup_mem_of_nonempty (f := Finsupp.degree) (support_nonempty.mpr hf)
    intro h
    have hcoeff : g.coeff m = f.coeff m := by
      simp [g,coeff_homogeneousComponent,show m.degree = f.totalDegree from he]
    rw [h,MvPolynomial.coeff_zero] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff.symm
  let step : Fin (n+1) → MvPolynomial (Fin n) ℤ := Fin.cases 1 X
  let G : MvPolynomial (Fin n) ℤ := eval₂Hom C step g
  have hgood : ∃ c : Fin n → ℤ, g.eval (Fin.cases 1 c) ≠ 0 := by
    by_contra! h
    have hG : G = 0 := by
      apply MvPolynomial.funext
      intro u
      change eval u (eval₂ C step g) = eval u 0
      rw [map_zero, ← eval_assoc]
      have he : eval u ∘ step = Fin.cases 1 u := by
        funext i
        cases i using Fin.cases <;> simp [step]
      exact he.symm ▸ h u
    let q := map (Int.castRingHom ℚ) g
    have hq : q ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hg
    have hh : q.IsHomogeneous f.totalDegree := (homogeneousComponent_isHomogeneous _ _).map _
    apply hq
    letI : Infinite ℚ := Infinite.of_injective (Int.cast : ℤ → ℚ) Int.cast_injective
    let J : Fin (n+1) → Set ℚ := Fin.cases ({0}ᶜ) (fun _ => Set.univ)
    apply MvPolynomial.funext_set J (fun i => by
      cases i using Fin.cases
      · exact Set.finite_singleton 0 |>.infinite_compl
      · exact Set.infinite_univ)
    intro x hx
    have hx0 : x 0 ≠ 0 := hx 0 (Set.mem_univ _)
    let u : Fin n → ℚ := fun i => x i.succ / x 0
    have hF : eval₂Hom (Int.castRingHom ℚ) u G = q.eval (Fin.cases 1 u) := by
      unfold G q
      rw [eval_map]
      change eval₂ (Int.castRingHom ℚ) u (eval₂ C step g) =
        eval₂ (Int.castRingHom ℚ) (Fin.cases 1 u) g
      rw [← eval₂_assoc]
      congr 1
      funext i
      cases i using Fin.cases <;> simp [step]
    have hx' : (fun i => x 0 * Fin.cases 1 u i) = x := by
      funext i
      cases i using Fin.cases
      · simp
      · simp only [Fin.cases_succ, u]
        exact mul_div_cancel₀ _ hx0
    rw [← hx', eval_scaled_of_homogeneous hh, ← hF, hG, map_zero, mul_zero, map_zero]
  obtain ⟨c,hc⟩ := hgood
  obtain ⟨hle,htop⟩ := shearedPolynomial_top_coeff c f
  have hdeg := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero
    (show (shearedPolynomial c f).coeff f.totalDegree ≠ 0 by
      rw [htop]
      exact C_ne_zero.mpr hc))
  exact ⟨c, _, hc, by rw [Polynomial.leadingCoeff, hdeg, htop]⟩

end IntegerBoxSieve

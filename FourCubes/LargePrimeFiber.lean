module

public import FourCubes.IntegerBoxSieve
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Int.NatAbs

@[expose] public section

namespace IntegerBoxSieve

open scoped Classical

/-- The number of distinct prime factors at least `b` is bounded by
any exponent `d` for which the integer is at most `b^d`. -/
theorem card_large_primeFactors_le {a b d : ℕ} (ha : 0 < a) (hb : 1 < b) (h : a ≤ b^d) :
    (a.primeFactors.filter fun p => b ≤ p).card ≤ d := by
  let P := a.primeFactors.filter fun p => b ≤ p
  have hprod : ∏ p ∈ P, p ∣ a :=
    (Finset.prod_dvd_prod_of_subset P a.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd a)
  apply (Nat.pow_le_pow_iff_right hb).mp
  calc
    b ^ P.card = ∏ _ ∈ P, b := by simp
    _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ a := Nat.le_of_dvd ha hprod
    _ ≤ b^d := h

/-- A common divisor bigger than the entire coordinate interval can
contribute at most one lift for each residue root. -/
theorem card_dvd_eval_le_of_large_prime (A : Polynomial ℤ) (p N : ℕ) (hp : p.Prime)
    (hN : 2*N < p) (hA : ¬ (p : ℤ) ∣ A.leadingCoeff) :
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t => (p : ℤ) ∣ A.eval t).card) ≤
      A.natDegree := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let g := Int.castRingHom (ZMod p)
  let F := A.map g
  have hlead : g A.leadingCoeff ≠ 0 := fun hz =>
    hA ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hF : F ≠ 0 := by
    intro hz
    have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero g hlead
    change F.leadingCoeff = g A.leadingCoeff at h
    rw [hz,Polynomial.leadingCoeff_zero] at h
    exact hlead h.symm
  have h₁ : (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t => (p : ℤ) ∣ A.eval t).card) ≤
      F.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun t : ℤ => (t : ZMod p))
    · intro t ht
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hF).mpr
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Finset.mem_filter.mp ht).2
      rw [Polynomial.IsRoot]
      change (A.map g).eval (g t) = 0
      rw [Polynomial.eval_map,Polynomial.eval₂_at_apply]
      exact hd
    · intro t ht s hs he
      obtain ⟨ht₀,ht₁⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
      obtain ⟨hs₀,hs₁⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
      have hab : (s-t).natAbs < p := by
        rcases Int.natAbs_eq (s-t) with h | h <;> omega
      have hz : s-t = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hab)
      omega
  exact h₁.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))

/-- The sum of the absolute values of the coefficients gives a uniform
growth bound on an integer box. -/
theorem natAbs_eval_le_sum_coeff_mul_pow {σ : Type*} [Fintype σ] (F : MvPolynomial σ ℤ)
    (u : σ → ℤ) (M : ℕ) (h : ∀ i, (u i).natAbs ≤ M) :
    (F.eval u).natAbs ≤ (∑ m ∈ F.support, (F.coeff m).natAbs) * (M+1)^F.totalDegree := by
  classical
  rw [MvPolynomial.eval_eq,Finset.sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [Int.natAbs_mul]
  apply Nat.mul_le_mul_left
  change Int.natAbsHom (∏ i ∈ m.support, u i ^ m i) ≤ _
  rw [map_prod]
  simp only [Int.natAbsHom_apply, Int.natAbs_pow]
  have hd : m.degree ≤ F.totalDegree := Finset.le_sup (f := Finsupp.degree) hm
  calc
    _ ≤ ∏ i ∈ m.support, (M+1)^m i :=
      Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_left ((h i).trans (Nat.le_succ _)) _
    _ = (M+1)^m.degree := by rw [Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hd

/-- A sufficiently large prime divisor of the eliminant at a fixed
base point is one of a bounded number of primes. Each such prime
contributes at most the univariate degree to the fiber. -/
theorem card_largePrime_fiber_le (A : Polynomial ℤ) (E : ℤ) (N k : ℕ)
    (hN : 0 < N) (hE : E ≠ 0) (hgrowth : E.natAbs ≤ (N+1)^k)
    (hcoeff : A.leadingCoeff.natAbs ≤ 2*N) (hA : A.leadingCoeff ≠ 0) :
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t =>
      ∃ p : ℕ, 2*N < p ∧ p.Prime ∧ (p : ℤ) ∣ E ∧ (p : ℤ) ∣ A.eval t).card) ≤
      k * A.natDegree := by
  classical
  let P := E.natAbs.primeFactors.filter fun p => 2*N < p
  let S (p : ℕ) := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t => (p : ℤ) ∣ A.eval t
  have hsub : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t =>
      ∃ p : ℕ, 2*N < p ∧ p.Prime ∧ (p : ℤ) ∣ E ∧ (p : ℤ) ∣ A.eval t) ⊆ P.biUnion S := by
    intro t ht
    obtain ⟨ht, p,hp,hprime,hdE,hdA⟩ := Finset.mem_filter.mp ht
    have hp' := Nat.mem_primeFactors.mpr
      ⟨hprime,Int.natCast_dvd.mp hdE,Int.natAbs_ne_zero.mpr hE⟩
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp',hp⟩,Finset.mem_filter.mpr ⟨ht,hdA⟩⟩
  have hP : P.card ≤ k := by
    refine (Finset.card_le_card (t := E.natAbs.primeFactors.filter (fun p => N+1 ≤ p)) ?_).trans
      (card_large_primeFactors_le (Int.natAbs_pos.mpr hE) (by omega) hgrowth)
    intro p hp
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm,by omega⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul P S A.natDegree
    (fun p hp => ?_)).trans (Nat.mul_le_mul_right _ hP))
  obtain ⟨hprime,hp⟩ := Finset.mem_filter.mp hp
  refine card_dvd_eval_le_of_large_prime A p N (Nat.prime_of_mem_primeFactors hprime) hp ?_
  intro hd
  have h := Int.natAbs_le_of_dvd_ne_zero hd hA
  simp only [Int.natAbs_natCast] at h
  omega

/-- A nonzero integral polynomial has at most its degree times the
side length to the dimension minus one zeros in an integer box. -/
theorem zero_boxCount_mul_le {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (hF : F ≠ 0) (N : ℕ) :
    boxCount (fun x => F.eval x = 0) N * (2*N+1) ≤ F.totalDegree * (2*N+1)^n := by
  classical
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let J := I.map ⟨(Int.cast : ℤ → ℚ), Int.cast_injective⟩
  let P := MvPolynomial.map (Int.castRingHom ℚ) F
  have hP : P ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hF
  have hJ : J.card = 2*N+1 := by
    rw [Finset.card_map]
    change (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = _
    rw [Int.card_Icc]
    omega
  have hcount : boxCount (fun x => F.eval x = 0) N ≤
      ((Fintype.piFinset fun _ : Fin n => J).filter (fun x => P.eval x = 0)).card := by
    rw [boxCount_eq_filter_card]
    apply Finset.card_le_card_of_injOn (fun x i => (x i : ℚ))
    · intro s hs
      simp only [Finset.mem_coe,Finset.mem_filter] at hs
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,?_⟩
      · exact Finset.mem_map.mpr ⟨s j, Finset.mem_Icc.mpr (mem_box.mp hs.1 j),rfl⟩
      · have he : P.eval (fun i => (s i : ℚ)) = (F.eval s : ℚ) :=
          (MvPolynomial.eval_map _ _ _).trans
            (MvPolynomial.eval₂_comp (Int.castRingHom ℚ) s F).symm
        rw [he,hs.2,Int.cast_zero]
    · intro s _ t _ hst
      funext i
      exact Int.cast_injective (congrFun hst i)
  have hbound := MvPolynomial.schwartz_zippel_totalDegree hP J
  have hcard : (0 : ℚ) < (J.card : ℚ)^n := by rw [hJ]; positivity
  have hJpos : (0 : ℚ) < J.card := by rw [hJ]; positivity
  have hboundQ : (((Fintype.piFinset fun _ : Fin n => J).filter
        (fun x => P.eval x = 0)).card : ℚ) / (J.card : ℚ)^n ≤
      (P.totalDegree : ℚ) / J.card := by exact_mod_cast hbound
  have hc : ((Fintype.piFinset fun _ : Fin n => J).filter (fun x => P.eval x = 0)).card *
      J.card ≤ P.totalDegree * J.card^n := by
    exact_mod_cast (div_le_div_iff₀ hcard hJpos).mp hboundQ
  have hD : P.totalDegree ≤ F.totalDegree := Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  rw [← hJ]
  exact (Nat.mul_le_mul_right _ hcount).trans (hc.trans (Nat.mul_le_mul_right _ hD))

end IntegerBoxSieve

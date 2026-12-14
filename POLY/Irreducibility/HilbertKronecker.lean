/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import POLY.Irreducibility.HilbertProgression

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Finsupp.Interval
public import FourCubes.Kronecker

/-!
# Kronecker's reduction for Hilbert's irreducibility theorem

The Kronecker substitution `x_k ↦ X ^ e_k` reduces irreducibility questions for polynomials in
several variables `x₁, …, x_s` to one variable. If `F` is irreducible over a factorial domain
`R` and its specialization `F_t` under a ring homomorphism `R →+* K` to a field factors as
`a * b`, then the Kronecker substitution of `a` is, up to a constant, the specialization of a
subproduct `P` of the irreducible factors of the Kronecker substitution `G` of `F`, provided those
factors stay irreducible. Inverting the substitution, `F_t` is then a multiple of the
specialization of `kroneckerInv P * kroneckerInv Q`, with `Q` the complementary subproduct; this
excludes `t` outside the zero set of a nonzero coefficient minor unless `F` itself is
proportional to `kroneckerInv P * kroneckerInv Q`, which by irreducibility forces one factor to be
constant. Hence Hilbert's irreducibility theorem in one variable `x`, together with the
nonvanishing of nonzero parameter polynomials, implies the theorem in several variables.

## Main definitions

* `POLY.MvPolynomial.kronecker e`: the Kronecker substitution `x_k ↦ X ^ e_k`.
* `POLY.MvPolynomial.kroneckerInv T e`: its left inverse on polynomials supported in `T`.
* `POLY.MvPolynomial.kroneckerFactors e F`: the irreducible factors of positive degree of the
  Kronecker substitution of `F`.

## Main results

* `POLY.exists_le_associated_of_mul_associated_prod`: splitting a product of primes between two
  factors.
* `POLY.MvPolynomial.irreducible_map_of_kronecker`: the pointwise reduction.
* `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map`: the reduction for properties
  holding on subprogressions.

## Implementation notes

The separating weight `e` is provided by TauCeti (`Finsupp.exists_injOn_weight`), and the
inversion of the substitution on separated supports by TauCeti's
`MvPolynomial.coeff_aeval_X_pow_weight`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 4.4, proof of Theorem 46 (the reduction to one variable by Kronecker's
  substitution).
-/

@[expose] public section

namespace POLY

/-- If `p * q` is associated to a product of primes `f i`, `i ∈ L`, then `p` and `q` are
associated to the products over complementary parts `I ≤ L` and `L - I`. -/
theorem exists_le_associated_of_mul_associated_prod {M₀ ι : Type*} [DecidableEq ι]
    [CommMonoidWithZero M₀] [IsCancelMulZero M₀] (f : ι → M₀) (L : Multiset ι)
    (hL : ∀ i ∈ L, Prime (f i))
    {p q : M₀} (h : Associated (p * q) (L.map f).prod) :
    ∃ I ≤ L, Associated p (I.map f).prod ∧ Associated q ((L - I).map f).prod := by
  induction L using Multiset.induction_on generalizing p q with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, associated_one_iff_isUnit,
      IsUnit.mul_iff] at h
    exact ⟨0, le_rfl, by simpa using h.1, by simpa using h.2⟩
  | cons a L ih =>
    have ha : Prime (f a) := hL a (Multiset.mem_cons_self a L)
    have hL' : ∀ i ∈ L, Prime (f i) := fun i hi ↦ hL i (Multiset.mem_cons_of_mem hi)
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    rcases ha.dvd_or_dvd ((dvd_mul_right _ _).trans h.symm.dvd) with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · rw [mul_assoc] at h
      obtain ⟨I, hI, hp, hq⟩ := ih hL' (Associated.of_mul_left h (Associated.refl _) ha.ne_zero)
      refine ⟨a ::ₘ I, Multiset.cons_le_cons a hI, ?_, ?_⟩
      · simpa using hp.mul_left (f a)
      · simpa using hq
    · rw [mul_left_comm] at h
      obtain ⟨I, hI, hp, hq⟩ := ih hL' (Associated.of_mul_left h (Associated.refl _) ha.ne_zero)
      refine ⟨I, hI.trans (Multiset.le_cons_self L a), hp, ?_⟩
      rw [Multiset.cons_sub_of_le a hI]
      simpa using hq.mul_left (f a)

namespace MvPolynomial

open _root_.MvPolynomial Finsupp

section Kronecker

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The **Kronecker substitution** `x_k ↦ X ^ e_k` from polynomials in the variables `σ` to
polynomials in one variable; it sends the monomial `c x^d` to `c X ^ (weight e d)`. -/
noncomputable def kronecker (e : σ → ℕ) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval fun k ↦ Polynomial.X ^ e k

/-- A left inverse of the Kronecker substitution on the polynomials supported in `T`, when
`weight e` is injective on `T`: the coefficient of `x^d`, `d ∈ T`, is that of `X ^ (weight e d)`.
-/
noncomputable def kroneckerInv (T : Finset (σ →₀ ℕ)) (e : σ → ℕ) (q : Polynomial R) :
    MvPolynomial σ R :=
  ∑ d ∈ T, monomial d (q.coeff (weight e d))

/-- The Kronecker substitution commutes with maps of the coefficients. -/
theorem kronecker_map (f : R →+* S) (e : σ → ℕ) (p : MvPolynomial σ R) :
    kronecker e (map f p) = (kronecker e p).map f := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [kronecker]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp_all [kronecker]

/-- `kroneckerInv` commutes with maps of the coefficients. -/
theorem kroneckerInv_map (f : R →+* S) (T : Finset (σ →₀ ℕ)) (e : σ → ℕ) (q : Polynomial R) :
    kroneckerInv T e (q.map f) = map f (kroneckerInv T e q) := by
  simp [kroneckerInv, map_sum]

/-- `kroneckerInv` commutes with multiplication by constants. -/
theorem kroneckerInv_C_mul (T : Finset (σ →₀ ℕ)) (e : σ → ℕ) (c : R) (q : Polynomial R) :
    kroneckerInv T e (Polynomial.C c * q) = C c * kroneckerInv T e q := by
  simp [kroneckerInv, Finset.mul_sum, C_mul_monomial]

/-- `kroneckerInv` inverts the Kronecker substitution on polynomials supported in `T`. -/
theorem kroneckerInv_kronecker {T : Finset (σ →₀ ℕ)} {e : σ → ℕ}
    (he : Set.InjOn (weight e) (T : Set (σ →₀ ℕ))) {p : MvPolynomial σ R}
    (hp : p.support ⊆ T) : kroneckerInv T e (kronecker e p) = p := by
  classical
  ext μ
  simp only [kroneckerInv, coeff_sum, coeff_monomial, Finset.sum_ite_eq', kronecker]
  split_ifs with hμ
  · exact coeff_aeval_X_pow_weight he (by exact_mod_cast hp) hμ
  · exact (MvPolynomial.notMem_support_iff.1 fun h ↦ hμ (hp h)).symm

/-- Polynomials of total degree at most `D` are supported in a set `T` that contains every
exponent of degree at most `D`. -/
theorem support_subset_of_totalDegree_le {T : Finset (σ →₀ ℕ)}
    {D : ℕ} (hT : ∀ d : σ →₀ ℕ, (d.sum fun _ n ↦ n) ≤ D → d ∈ T)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ D) : p.support ⊆ T :=
  fun _ hd ↦ hT _ ((le_totalDegree hd).trans hp)

/-- Mapping the coefficients does not increase the total degree. -/
private theorem totalDegree_map_le (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

end Kronecker

section Proportional

variable {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}

/-- In a domain, a divisor of a nonzero polynomial has at most its total degree. -/
theorem totalDegree_le_of_dvd {p q : MvPolynomial (Fin s) R} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨k, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

variable [UniqueFactorizationMonoid R]

/-- Let `F` be irreducible of positive total degree. For polynomials `A` and `B`, either one of
them is constant, or `F` and `A * B` are not proportional: some `2 × 2` minor of their
coefficients is nonzero. -/
theorem totalDegree_eq_zero_or_exists_coeff_mul_sub_ne_zero {F : MvPolynomial (Fin s) R}
    (hF : Irreducible F) (hF0 : 0 < F.totalDegree) (A B : MvPolynomial (Fin s) R) :
    (A.totalDegree = 0 ∨ B.totalDegree = 0) ∨
      ∃ α β, F.coeff α * (A * B).coeff β - F.coeff β * (A * B).coeff α ≠ 0 := by
  by_contra! h
  obtain ⟨⟨hA, hB⟩, hD⟩ := h
  obtain ⟨α, hα⟩ : ∃ α, F.coeff α ≠ 0 := ne_zero_iff.1 hF.ne_zero
  have hprop : C (F.coeff α) * (A * B) = C ((A * B).coeff α) * F := by
    ext β
    simp only [coeff_C_mul]
    linear_combination hD α β
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  have hw : C ((A * B).coeff α) * F ≠ 0 := by
    rw [← hprop]
    exact mul_ne_zero (C_ne_zero.2 hα) (mul_ne_zero hA0 hB0)
  have hFp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.1 hF
  have hdvd : F ∣ C (F.coeff α) * A * B := ⟨C ((A * B).coeff α), by rw [mul_assoc, hprop, mul_comm]⟩
  rcases hFp.dvd_or_dvd hdvd with h1 | ⟨g, rfl⟩
  · rcases hFp.dvd_or_dvd h1 with hC | ⟨g, rfl⟩
    · have := totalDegree_le_of_dvd hC (C_ne_zero.2 hα)
      rw [totalDegree_C] at this
      omega
    · have h3 := mul_right_cancel₀ hF.ne_zero
        (show C (F.coeff α) * g * B * F = C (((F * g) * B).coeff α) * F by rw [← hprop]; ring)
      have := totalDegree_le_of_dvd (Dvd.intro_left _ h3) (left_ne_zero_of_mul hw)
      rw [totalDegree_C] at this
      omega
  · have h3 := mul_right_cancel₀ hF.ne_zero
      (show C (F.coeff α) * g * A * F = C ((A * (F * g)).coeff α) * F by rw [← hprop]; ring)
    have := totalDegree_le_of_dvd (Dvd.intro_left _ h3) (left_ne_zero_of_mul hw)
    rw [totalDegree_C] at this
    omega

end Proportional

section Reduction

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  {s : ℕ}

/-- The irreducible factors of positive degree of the Kronecker substitution of `F`. -/
noncomputable def kroneckerFactors (e : Fin s → ℕ) (F : MvPolynomial (Fin s) R) :
    Multiset (Polynomial R) :=
  (UniqueFactorizationMonoid.factors (kronecker e F)).filter (0 < ·.natDegree)

omit [IsDomain R] in
/-- If the leading coefficient of the Kronecker substitution `G` of `F` survives `ψ`, then the
image of `G` under `ψ` is associated to the product of the images of its irreducible factors
of positive degree. -/
theorem associated_map_kronecker_prod (ψ : R →+* K) (e : Fin s → ℕ)
    {F : MvPolynomial (Fin s) R} (hlc : ψ (kronecker e F).leadingCoeff ≠ 0) :
    Associated ((kronecker e F).map ψ) (((kroneckerFactors e F).map (Polynomial.map ψ)).prod) := by
  classical
  set G := kronecker e F
  have hG0 : G ≠ 0 := fun h ↦ hlc (by simp [h])
  have hGt0 : G.map ψ ≠ 0 := fun h ↦ hlc (by
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h, Polynomial.coeff_zero])
  have h1 := ((UniqueFactorizationMonoid.factors_prod hG0).map (Polynomial.mapRingHom ψ)).symm
  rw [Polynomial.coe_mapRingHom, Polynomial.map_multiset_prod,
    ← Multiset.filter_add_not (0 < ·.natDegree) (UniqueFactorizationMonoid.factors G),
    Multiset.map_add, Multiset.prod_add] at h1
  refine h1.trans ((associated_mul_isUnit_left_iff ?_).2 (Associated.refl _))
  rw [← Multiset.prod_toList]
  refine List.prod_isUnit fun g' hg' ↦ ?_
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toList.1 hg')
  obtain ⟨hgG, hg0⟩ := Multiset.mem_filter.1 hg
  have hdvd : g.map ψ ∣ G.map ψ :=
    Polynomial.map_dvd ψ (UniqueFactorizationMonoid.dvd_of_mem_factors hgG)
  have hne : g.map ψ ≠ 0 := fun h ↦ hGt0 (zero_dvd_iff.1 (h ▸ hdvd))
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hne]
  have := Polynomial.natDegree_map_le (f := ψ) (p := g)
  have := not_lt.1 hg0
  exact_mod_cast (by omega : (g.map ψ).natDegree = 0)

omit [IsDomain R] in
/-- **Kronecker's reduction, pointwise.** Let `F` have positive total degree, `weight e`
injective on a set `T` of exponents containing those of degree at most that of `F`, and
`ψ : R →+* K`. Suppose that `ψ` keeps the leading coefficient of the Kronecker substitution
`G` of `F`, that the images of the irreducible factors of positive degree of `G` are
irreducible, and that for every subproduct `P` of these factors with complementary subproduct
`Q`, either `kroneckerInv P` or `kroneckerInv Q` is constant or the image of `F` is not a
multiple of the image of `kroneckerInv P * kroneckerInv Q`. Then the image of `F` is
irreducible. -/
theorem irreducible_map_of_kronecker [DecidableEq R] (ψ : R →+* K) {F : MvPolynomial (Fin s) R}
    (hF0 : 0 < F.totalDegree) {T : Finset (Fin s →₀ ℕ)} {e : Fin s → ℕ}
    (he : Set.InjOn (weight e) (T : Set (Fin s →₀ ℕ)))
    (hT : ∀ d : Fin s →₀ ℕ, (d.sum fun _ n ↦ n) ≤ F.totalDegree → d ∈ T)
    (hlc : ψ (kronecker e F).leadingCoeff ≠ 0)
    (hirr : ∀ g ∈ kroneckerFactors e F, Irreducible (g.map ψ))
    (hprop : ∀ I ≤ kroneckerFactors e F,
      ((kroneckerInv T e I.prod).totalDegree = 0 ∨
        (kroneckerInv T e (kroneckerFactors e F - I).prod).totalDegree = 0) ∨
      ∀ κ : K, map ψ F ≠ C κ * map ψ
        (kroneckerInv T e I.prod * kroneckerInv T e (kroneckerFactors e F - I).prod)) :
    Irreducible (map ψ F) := by
  set M := kroneckerFactors e F
  have hassoc := associated_map_kronecker_prod ψ e hlc
  have hGt0 : (kronecker e F).map ψ ≠ 0 := fun h ↦ hlc (by
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h, Polynomial.coeff_zero])
  rw [← kronecker_map] at hassoc hGt0
  have hFt0 : map ψ F ≠ 0 := fun h ↦ hGt0 (by rw [h, map_zero])
  have hFsupp : F.support ⊆ T := support_subset_of_totalDegree_le hT le_rfl
  refine irreducible_iff.2 ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨κ, -, hκ⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have hdeg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ hlc
    rw [← kronecker_map, hκ] at hdeg
    have hCK : kronecker (σ := Fin s) e (C κ) = Polynomial.C κ := by simp [kronecker]
    have hCR : ∀ c : R, kronecker (σ := Fin s) e (C c) = Polynomial.C c := fun c ↦ by
      simp [kronecker]
    rw [hCK, Polynomial.natDegree_C] at hdeg
    have hG : kronecker e F = kronecker e (C ((kronecker e F).coeff 0)) := by
      rw [hCR]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg.symm
    have := congrArg (kroneckerInv T e) hG
    rw [kroneckerInv_kronecker he hFsupp, kroneckerInv_kronecker he
      (support_subset_of_totalDegree_le hT (by simp))] at this
    rw [this, totalDegree_C] at hF0
    exact lt_irrefl 0 hF0
  · by_contra! hnu
    have ha0 : a ≠ 0 := fun h ↦ hFt0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hFt0 (by rw [hab, h, mul_zero])
    have hdeg : a.totalDegree + b.totalDegree ≤ F.totalDegree := by
      rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab]
      exact totalDegree_map_le ψ F
    have hasupp : a.support ⊆ T := support_subset_of_totalDegree_le hT (by omega)
    have hbsupp : b.support ⊆ T := support_subset_of_totalDegree_le hT (by omega)
    rw [hab, map_mul] at hassoc
    obtain ⟨I, hI, hIa, hIb⟩ := exists_le_associated_of_mul_associated_prod (Polynomial.map ψ) M
      (fun g hg ↦ (hirr g hg).prime) hassoc
    rw [← Polynomial.map_multiset_prod] at hIa hIb
    obtain ⟨u, hu⟩ := hIa.symm
    obtain ⟨κ₁, -, hκ₁⟩ := Polynomial.isUnit_iff.1 u.isUnit
    obtain ⟨v, hv⟩ := hIb.symm
    obtain ⟨κ₂, -, hκ₂⟩ := Polynomial.isUnit_iff.1 v.isUnit
    have ha : a = C κ₁ * map ψ (kroneckerInv T e I.prod) := by
      rw [← kroneckerInv_kronecker he hasupp, ← hu, ← hκ₁, mul_comm, kroneckerInv_C_mul,
        kroneckerInv_map]
    have hb : b = C κ₂ * map ψ (kroneckerInv T e (M - I).prod) := by
      rw [← kroneckerInv_kronecker he hbsupp, ← hv, ← hκ₂, mul_comm, kroneckerInv_C_mul,
        kroneckerInv_map]
    rcases hprop I hI with (hA | hB) | hne
    · rw [totalDegree_eq_zero_iff_eq_C.1 hA, map_C, ← C_mul] at ha
      refine hnu.1 (ha ▸ (isUnit_iff_ne_zero.2 fun h ↦ ha0 ?_).map C)
      rw [ha, h, C_0]
    · rw [totalDegree_eq_zero_iff_eq_C.1 hB, map_C, ← C_mul] at hb
      refine hnu.2 (hb ▸ (isUnit_iff_ne_zero.2 fun h ↦ hb0 ?_).map C)
      rw [hb, h, C_0]
    · exact hne (κ₁ * κ₂) (by simp only [hab, ha, hb, map_mul]; ring)

/-- **Kronecker's reduction** of Hilbert's irreducibility theorem from several variables to one.
Let `φ t : R →+* K` be ring homomorphisms indexed by `t ∈ ℤ^r`. Suppose that every nonzero
`c ∈ R` has `φ t c ≠ 0` on subprogressions of every progression, and that every irreducible
`g ∈ R[X]` of positive degree has irreducible image under `φ t` on subprogressions of every
progression. Then the same holds for every irreducible `F ∈ R[x₁, …, x_s]` of positive total
degree. -/
theorem holdsOnSubprogressions_irreducible_map {r : ℕ} (φ : (Fin r → ℤ) → R →+* K)
    (h₀ : ∀ c : R, c ≠ 0 → HoldsOnSubprogressions fun t ↦ φ t c ≠ 0)
    (h₁ : ∀ g : Polynomial R, Irreducible g → 0 < g.natDegree →
      HoldsOnSubprogressions fun t ↦ Irreducible (g.map (φ t)))
    {F : MvPolynomial (Fin s) R} (hF : Irreducible F) (hF0 : 0 < F.totalDegree) :
    HoldsOnSubprogressions fun t ↦ Irreducible (map (φ t) F) := by
  classical
  set T : Finset (Fin s →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ ↦ F.totalDegree)
  obtain ⟨e, he⟩ := Finsupp.exists_injOn_weight T
  have hT : ∀ d : Fin s →₀ ℕ, (d.sum fun _ n ↦ n) ≤ F.totalDegree → d ∈ T := fun d hd ↦ by
    rw [Finset.mem_Iic]
    intro k
    exact (Finsupp.le_degree k d).trans hd
  have hG0 : kronecker e F ≠ 0 := fun h ↦ hF.ne_zero (by
    rw [← kroneckerInv_kronecker he (support_subset_of_totalDegree_le hT le_rfl), h]
    simp [kroneckerInv])
  set M := kroneckerFactors e F
  have c₂ : HoldsOnSubprogressions fun t ↦ ∀ g ∈ M.toFinset, Irreducible (g.map (φ t)) :=
    holdsOnSubprogressions_forall_mem _ fun g hg ↦ by
      obtain ⟨hgG, hg0⟩ := Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hg)
      exact h₁ g (UniqueFactorizationMonoid.irreducible_of_factor g hgG) hg0
  have c₃ : HoldsOnSubprogressions fun t ↦ ∀ I ∈ M.powerset.toFinset,
      ((kroneckerInv T e I.prod).totalDegree = 0 ∨
        (kroneckerInv T e (M - I).prod).totalDegree = 0) ∨
      ∀ κ : K, map (φ t) F ≠ C κ * map (φ t)
        (kroneckerInv T e I.prod * kroneckerInv T e (M - I).prod) :=
    holdsOnSubprogressions_forall_mem _ fun I _ ↦ by
      rcases totalDegree_eq_zero_or_exists_coeff_mul_sub_ne_zero hF hF0
        (kroneckerInv T e I.prod) (kroneckerInv T e (M - I).prod) with h | ⟨α, β, h⟩
      · exact holdsOnSubprogressions_true.mono fun _ _ ↦ Or.inl h
      · refine (h₀ _ h).mono fun t ht ↦ Or.inr fun κ hκ ↦ ht ?_
        have hc : ∀ γ, φ t (F.coeff γ) = κ * φ t ((kroneckerInv T e I.prod *
            kroneckerInv T e (M - I).prod).coeff γ) := fun γ ↦ by
          simpa only [coeff_map, coeff_C_mul] using
            congrArg (fun p : MvPolynomial (Fin s) K ↦ p.coeff γ) hκ
        rw [map_sub, map_mul, map_mul, hc α, hc β]
        ring
  refine ((h₀ _ (Polynomial.leadingCoeff_ne_zero.2 hG0)).and (c₂.and c₃)).mono
    fun t ⟨ht₁, ht₂, ht₃⟩ ↦ irreducible_map_of_kronecker (φ t) hF0 he hT ht₁
      (fun g hg ↦ ht₂ g (Multiset.mem_toFinset.2 hg))
      fun I hI ↦ ht₃ I (Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hI))

end Reduction

end MvPolynomial

end POLY

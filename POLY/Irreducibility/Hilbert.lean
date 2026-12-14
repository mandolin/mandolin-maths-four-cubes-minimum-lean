/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import POLY.Irreducibility.HilbertIntegral
public import POLY.Irreducibility.HilbertKronecker
public import POLY.Irreducibility.HilbertResolvent

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import POLY.Irreducibility.HilbertFrobenius

@[expose] public section

/-!
# Hilbert's irreducibility theorem

Let `K` be a number field (for instance `ℚ`). Hilbert's irreducibility theorem (synopsis item
5.10) states: if `F₁, …, F_h ∈ K[t₁, …, t_r, x₁, …, x_s]` are irreducible, none of them lying
in `K[t₁, …, t_r]`, and `F₀ ∈ K[t₁, …, t_r]` is nonzero, then there are an integer `a ≥ 1` and
`b ∈ ℤ^r` such that for every `t* ∈ ℤ^r` with `t* ≡ b (mod a)` one has `F₀(t*) ≠ 0` and every
specialization `F_j(t*, x₁, …, x_s)` is irreducible in `K[x₁, …, x_s]`. In particular, an
irreducible `F ∈ K[t][x]` of positive degree in `x` has `F(t₀, x)` irreducible in `K[x]` for
infinitely many integers `t₀`.

The polynomials in the variables `t` and `x` are written as polynomials in the variables
`Fin r ⊕ Fin s`, the left summand carrying the parameters `t` and the right summand the
variables `x`; "not in `K[t₁, …, t_r]`" means not in the image of `MvPolynomial.rename Sum.inl`.
The specialization `t ↦ t*` is `POLY.MvPolynomial.specialize`.

## Main definitions

* `POLY.MvPolynomial.specialize t`: the substitution of the values `t` for the left variables
  of a polynomial in the variables `ι ⊕ κ`.
* `POLY.MvPolynomial.sumUniqueAlgEquiv`: polynomials in the variables `ι ⊕ κ`, `κ` a singleton,
  as polynomials in one variable over polynomials in the variables `ι`.
* `POLY.MvPolynomial.sumAlgEquivRight`: polynomials in the variables `ι ⊕ κ` as polynomials in
  the variables `κ` over polynomials in the variables `ι`.
* `POLY.MvPolynomial.paramAffineSubst`: the affine substitution `t_i ↦ v_i + u t_i` of the
  parameters.
* `POLY.MvPolynomial.WeakHilbertProperty K r`: every monic irreducible `H ∈ K[t₁, …, t_r][y]`
  has an irreducible specialization `H(t₀, y)` with `t₀ ∈ ℤ^r`.
* `POLY.MvPolynomial.finTwoAlgEquiv`: polynomials in two variables as `R[X][X]`.

## Main results

* `POLY.MvPolynomial.exists_prime_forall_not_isRoot_map_eval`: Schinzel's Lemma 2, the absence
  of roots of the specializations of an irreducible monic polynomial on a residue class modulo
  a prime.
* `POLY.MvPolynomial.weakHilbertProperty`: the weak Hilbert property for every number of
  parameters.
* `POLY.MvPolynomial.holdsOnSubprogressions_forall_not_isRoot_map_eval`: the absence of roots
  of the specializations of a monic polynomial without a root in `K(t₁, …, t_r)`.
* `POLY.MvPolynomial.holdsOnProgression_irreducible_map_eval`: the theorem for a single
  polynomial in one variable `x`.
* `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_specialize`: a single polynomial in
  several variables `x` has irreducible specializations on a subprogression of every
  progression.
* `POLY.MvPolynomial.exists_forall_irreducible_specialize`: Hilbert's irreducibility theorem
  over a number field, with an arithmetic progression of specializations.
* `POLY.Polynomial.infinite_setOf_irreducible_map_eval`: the one-parameter, one-variable
  consequence.

## Implementation notes

Everything is reduced to the weak Hilbert property for one parameter
(`POLY.Polynomial.exists_irreducible_map_evalRingHom`, in `POLY.Irreducibility.HilbertIntegral`:
a monic irreducible `F ∈ K[t][x]` has an irreducible specialization `F(t₀, x)` with `t₀ ∈ ℤ`,
proved by a `𝔭`-adic form of Dörge's argument). The theorems along the chain are first proved
for a field with the weak Hilbert property for `r` parameters
(`POLY.MvPolynomial.WeakHilbertProperty`), and the property is then proved by induction on
`r`.

* Schinzel's Lemma 2 (p. 299) follows from the weak Hilbert property; Schinzel instead counts
  points modulo primes of degree one (Theorem F2, p. 504, the Lang–Weil estimate). An
  irreducible specialization `H(t₀, y)` of degree greater than one, scaled to be integral, has
  no root modulo some prime `𝔭` of `𝓞_K` outside any finite set: by Jordan's lemma some
  element of its Galois group fixes no root, and by the Chebotarev density theorem of TauCeti
  (`NumberField.Chebotarev.infinite_frobeniusPrimeSet`) it is a Frobenius element at
  infinitely many primes (`POLY.Polynomial.exists_notMem_forall_eval_notMem`). Then
  `H(t*, y)` has no root in `K` for `t* ≡ t₀` modulo the prime number below `𝔭`.
* The weak Hilbert property for `r + 1` parameters follows from the full theorem for `r`
  parameters and two variables, which gives `c ∈ ℤ^r` with `H(t₁, c, y)` irreducible in
  `K[t₁, y]`, and from the property for one parameter applied to `H(t₁, c, y)`.

* For an irreducible `F ∈ K[t₁, …, t_r][x]` of positive degree in `x`, the integral
  normalization of `F` is monic and irreducible over `K(t₁, …, t_r)`, and the resolvent
  reduction (`POLY.Polynomial.exists_monic_resolvent`) yields a monic polynomial without a root
  in `K(t₁, …, t_r)` whose specializations without a root in `K` certify the irreducibility of
  the specializations of `F`; the vanishing of the leading coefficient is detected by the roots
  of `y² - l² t₁`.
* Schinzel's Lemma 2 gives, for each irreducible monic factor of degree greater than one, a
  residue class modulo a prime not dividing a given modulus; the Chinese remainder theorem
  places it inside any given progression.

* An affine substitution `t ↦ b + a t` of the parameters preserves irreducibility, so a
  polynomial with irreducible specializations on some progression has them on a subprogression
  of every progression; refining progressions successively handles finitely many conditions
  (`POLY.HoldsOnSubprogressions`).
* The condition `F₀(t*) ≠ 0` is the irreducibility of the specialization of the irreducible
  polynomial `F₀(t) x + 1`.
* Kronecker's substitution reduces several variables `x₁, …, x_s` to one
  (`POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map`).

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Definition 21 and Theorem 46, p. 298 (finite extensions of `ℚ`).
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.4.1, p. 65 (one polynomial
  `f(t, x)` over `ℚ`), with Dörge's proof on pp. 65–68.
-/

namespace POLY

namespace MvPolynomial
open _root_.MvPolynomial

variable {ι κ R : Type*} [CommSemiring R]

/-- The **specialization** at `t : ι → R` of polynomials in the variables `ι ⊕ κ`: the
`R`-algebra homomorphism to polynomials in the variables `κ` that substitutes the value `t i`
for the variable `inl i` and keeps each variable `inr k`. -/
noncomputable def specialize (t : ι → R) : MvPolynomial (ι ⊕ κ) R →ₐ[R] MvPolynomial κ R :=
  aeval (Sum.elim (fun i ↦ C (t i)) X)

/-- The specialization at `t` is evaluation at `Sum.elim (C ∘ t) X`. -/
theorem specialize_def (t : ι → R) :
    specialize (κ := κ) t = aeval (Sum.elim (fun i ↦ C (t i)) X) :=
  (rfl)

/-- The specialization at `t` sends the parameter variable `inl i` to the constant `t i`. -/
@[simp]
theorem specialize_X_inl (t : ι → R) (i : ι) :
    specialize (κ := κ) t (X (Sum.inl i)) = C (t i) := by
  simp [specialize]

/-- The specialization at `t` keeps the variable `inr k`. -/
@[simp]
theorem specialize_X_inr (t : ι → R) (k : κ) :
    specialize t (X (Sum.inr k) : MvPolynomial (ι ⊕ κ) R) = X k := by
  simp [specialize]

/-- The specialization of a polynomial in the parameters alone is its value at `t`. -/
@[simp]
theorem specialize_rename_inl (t : ι → R) (p : MvPolynomial ι R) :
    specialize (κ := κ) t (rename Sum.inl p) = C (eval t p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Polynomials in the variables `ι ⊕ κ`, with `κ` a singleton, as polynomials in one variable
over polynomials in the variables `ι`. -/
noncomputable def sumUniqueAlgEquiv (ι κ R : Type*) [CommSemiring R] [Unique κ] :
    MvPolynomial (ι ⊕ κ) R ≃ₐ[R] Polynomial (MvPolynomial ι R) :=
  AlgEquiv.ofAlgHom (aeval (Sum.elim (fun i ↦ Polynomial.C (X i)) fun _ ↦ Polynomial.X))
    (Polynomial.aevalTower (rename Sum.inl) (X (Sum.inr default)))
    (by ext : 2 <;> simp) (by ext (i | k) : 1 <;> simp [Unique.eq_default])

variable [Unique κ]

/-- `sumUniqueAlgEquiv` sends the variable `inl i` to the constant `X i`. -/
@[simp]
theorem sumUniqueAlgEquiv_X_inl (i : ι) :
    sumUniqueAlgEquiv ι κ R (X (Sum.inl i)) = Polynomial.C (X i) := by
  simp [sumUniqueAlgEquiv]

/-- `sumUniqueAlgEquiv` sends the variable `inr k` to the variable `X`. -/
@[simp]
theorem sumUniqueAlgEquiv_X_inr (k : κ) :
    sumUniqueAlgEquiv ι κ R (X (Sum.inr k)) = Polynomial.X := by
  simp [sumUniqueAlgEquiv]

/-- `sumUniqueAlgEquiv` sends a polynomial in the variables `inl i` to a constant. -/
@[simp]
theorem sumUniqueAlgEquiv_rename_inl (p : MvPolynomial ι R) :
    sumUniqueAlgEquiv ι κ R (rename Sum.inl p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sumUniqueAlgEquiv]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Specialization at `t` corresponds, under `sumUniqueAlgEquiv` and `uniqueAlgEquiv`, to
evaluating the coefficients at `t`. -/
theorem uniqueAlgEquiv_specialize (t : ι → R) (p : MvPolynomial (ι ⊕ κ) R) :
    uniqueAlgEquiv R κ (specialize t p) = (sumUniqueAlgEquiv ι κ R p).map (eval t) := by
  have : ((uniqueAlgEquiv R κ).toAlgHom.comp (specialize t)) =
      (Polynomial.mapAlgHom (aeval t)).comp (sumUniqueAlgEquiv ι κ R).toAlgHom := by
    ext (i | k) : 1 <;> simp
  simpa using congr($this p)


section Affine

variable {ι κ K : Type*} [Field K]

/-- For `u ≠ 0`, the **affine substitution** `t_i ↦ v_i + u t_i` of the parameter variables
`inl i`, keeping the variables `inr k`, as an algebra automorphism. -/
noncomputable def paramAffineSubst (u : K) (hu : u ≠ 0) (v : ι → K) :
    MvPolynomial (ι ⊕ κ) K ≃ₐ[K] MvPolynomial (ι ⊕ κ) K :=
  AlgEquiv.ofAlgHom (aeval (Sum.elim (fun i ↦ C (v i) + u • X (Sum.inl i)) (X ∘ Sum.inr)))
    (aeval (Sum.elim (fun i ↦ u⁻¹ • (X (Sum.inl i) - C (v i))) (X ∘ Sum.inr)))
    (by
      ext (i | k) : 1
      · simp [hu]
      · simp)
    (by
      ext (i | k) : 1
      · simp [hu]
      · simp)

/-- Specializing after the affine substitution `t ↦ v + u t` is specializing at
`v + u t`. -/
theorem specialize_affineSubst (u : K) (hu : u ≠ 0) (v : ι → K) (t : ι → K)
    (p : MvPolynomial (ι ⊕ κ) K) :
    specialize t (paramAffineSubst u hu v p) = specialize (fun i ↦ v i + u * t i) p := by
  have : (specialize t).comp (paramAffineSubst (κ := κ) u hu v).toAlgHom =
      specialize (fun i ↦ v i + u * t i) := by
    ext (i | k) : 1 <;> simp [paramAffineSubst, smul_eq_C_mul]
  exact congr($this p)

/-- The inverse of the affine substitution maps polynomials in the parameters alone to
polynomials in the parameters alone. -/
theorem paramAffineSubst_symm_rename_inl (u : K) (hu : u ≠ 0) (v : ι → K) (p : MvPolynomial ι K) :
    (paramAffineSubst (κ := κ) u hu v).symm (rename Sum.inl p) =
      rename Sum.inl (aeval (fun i ↦ u⁻¹ • (X i - C (v i))) p) := by
  have : (paramAffineSubst (κ := κ) u hu v).symm.toAlgHom.comp (rename Sum.inl) =
      (rename Sum.inl).comp (aeval (fun i ↦ u⁻¹ • (X i - C (v i)))) := by
    ext i : 1
    simp [paramAffineSubst]
  exact congr($this p)

/-- The affine substitution maps a polynomial that is not a polynomial in the parameters alone
to such a polynomial. -/
theorem paramAffineSubst_notMem_range (u : K) (hu : u ≠ 0) (v : ι → K)
    {p : MvPolynomial (ι ⊕ κ) K} (hp : p ∉ Set.range (rename Sum.inl)) :
    paramAffineSubst u hu v p ∉ Set.range (rename Sum.inl) := by
  rintro ⟨q, hq⟩
  refine hp ⟨aeval (fun i ↦ u⁻¹ • (X i - C (v i))) q, ?_⟩
  rw [← paramAffineSubst_symm_rename_inl u hu v, hq, AlgEquiv.symm_apply_apply]

end Affine

section Reduction

variable {K : Type*} [Field K] {r s : ℕ}

/-- If every irreducible polynomial in `K[t₁, …, t_r, x₁, …, x_s]` that is not a polynomial in
the `t` alone has irreducible specializations on a progression, then each such polynomial has
irreducible specializations on a subprogression of every progression: apply the hypothesis
to the affine substitution `t ↦ b + a t` of the polynomial. -/
theorem holdsOnSubprogressions_irreducible_specialize_of_holdsOnProgression [CharZero K]
    (hcore : ∀ G : MvPolynomial (Fin r ⊕ Fin s) K, Irreducible G →
      G ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin s)) →
      HoldsOnProgression fun t : Fin r → ℤ ↦ Irreducible (specialize (fun i ↦ (t i : K)) G))
    {F : MvPolynomial (Fin r ⊕ Fin s) K}
    (hF : Irreducible F) (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin s))) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (specialize (fun i ↦ (t i : K)) F) := by
  refine holdsOnSubprogressions_of_forall fun a ha b ↦ ?_
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 ha)
  obtain ⟨a₁, ha₁, b₁, h⟩ := hcore _ (hF.map (paramAffineSubst (a : K) ha0 fun i ↦ (b i : K)))
    (paramAffineSubst_notMem_range _ ha0 _ hFx)
  refine ⟨a₁, ha₁, b₁, fun t ht ↦ ?_⟩
  have := h t ht
  simp only [specialize_affineSubst] at this
  simpa using this

/-- Polynomials in the variables `ι ⊕ κ` as polynomials in the variables `κ` over polynomials
in the variables `ι`. -/
noncomputable def sumAlgEquivRight (ι κ R : Type*) [CommSemiring R] :
    MvPolynomial (ι ⊕ κ) R ≃ₐ[R] MvPolynomial κ (MvPolynomial ι R) :=
  (renameEquiv R (Equiv.sumComm ι κ)).trans (sumAlgEquiv R κ ι)

/-- `sumAlgEquivRight` sends a polynomial in the variables `inl i` to a constant. -/
@[simp]
theorem sumAlgEquivRight_rename_inl {ι κ R : Type*} [CommSemiring R] (p : MvPolynomial ι R) :
    sumAlgEquivRight ι κ R (rename Sum.inl p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sumAlgEquivRight]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    simp [sumAlgEquivRight]

/-- Specialization at `t` is evaluation at `t` of the coefficients under `sumAlgEquivRight`. -/
theorem map_eval_sumAlgEquivRight {ι κ R : Type*} [CommSemiring R] (t : ι → R)
    (p : MvPolynomial (ι ⊕ κ) R) : map (eval t) (sumAlgEquivRight ι κ R p) = specialize t p := by
  have : (mapAlgHom (aeval t)).comp (sumAlgEquivRight ι κ R).toAlgHom = specialize t := by
    ext (i | k) : 1 <;> simp [sumAlgEquivRight]
  exact congr($this p)

/-- A polynomial whose roots detect the vanishing of a nonzero `l ∈ K[t₁, …, t_r]`: there is a
monic `Q ∈ K[t₁, …, t_r][y]` without a root in `K(t₁, …, t_r)` such that `l(t) ≠ 0` whenever
`Q(t, y)` has no root in `K`. For `r ≥ 1` take `Q = y² - l² t₁`; for `r = 0` take `Q = 1`. -/
theorem exists_monic_forall_not_isRoot_imp_eval_ne_zero {l : MvPolynomial (Fin r) K}
    (hl : l ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial (Fin r) K), Q.Monic ∧
      (∀ z : FractionRing (MvPolynomial (Fin r) K),
        ¬ (Q.map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K)))).IsRoot z) ∧
      ∀ t : Fin r → K, (∀ z : K, ¬ (Q.map (eval t)).IsRoot z) → eval t l ≠ 0 := by
  rcases r with _ | r
  · refine ⟨1, Polynomial.monic_one, by simp, fun t _ h ↦ hl ?_⟩
    rw [eq_C_of_isEmpty l, eval_C] at h
    rw [eq_C_of_isEmpty l, h, C_0]
  have hQm : (Polynomial.X ^ 2 - Polynomial.C (l ^ 2 * X 0) :
      Polynomial (MvPolynomial (Fin (r + 1)) K)).Monic :=
    Polynomial.monic_X_pow_sub_C _ two_ne_zero
  refine ⟨_, hQm, fun z hz ↦ ?_, fun t ht h0 ↦ ht 0 (by simp [h0])⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨_, hQm, by
    rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hz⟩ :
      IsIntegral (MvPolynomial (Fin (r + 1)) K) z)
  have ha : a ^ 2 = l ^ 2 * X 0 :=
    IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin (r + 1)) K)) (by
      simpa [sub_eq_zero] using hz)
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [hl, X_ne_zero] at ha
  have := congrArg totalDegree ha
  rw [pow_two, pow_two, totalDegree_mul_of_isDomain ha0 ha0,
    totalDegree_mul_of_isDomain (mul_ne_zero hl hl) (X_ne_zero _),
    totalDegree_mul_of_isDomain hl hl, totalDegree_X] at this
  omega

variable [NumberField K]

/-- The **weak Hilbert property** of a field `K` for `r` parameters: every monic irreducible
`H ∈ K[t₁, …, t_r][y]` has an irreducible specialization `H(t₀, y) ∈ K[y]` at some
`t₀ ∈ ℤ^r`. -/
def WeakHilbertProperty (K : Type*) [Field K] (r : ℕ) : Prop :=
  ∀ H : Polynomial (MvPolynomial (Fin r) K), H.Monic → Irreducible H →
    ∃ t₀ : Fin r → ℤ, Irreducible (H.map (eval fun i ↦ (t₀ i : K)))

open scoped NumberField in
/-- A common denominator for a polynomial `H ∈ K[t₁, …, t_r][y]` over a number field: for some
nonzero `s ∈ 𝓞_K` the polynomial `H(t, y)` with roots scaled by `s` has coefficients in
`𝓞_K[t₁, …, t_r]`. -/
theorem exists_scaleRoots_mem_lifts (H : Polynomial (MvPolynomial (Fin r) K)) (hH : H.Monic) :
    ∃ s : 𝓞 K, s ≠ 0 ∧ H.scaleRoots (C (algebraMap (𝓞 K) K s)) ∈
      Polynomial.lifts (MvPolynomial.map (algebraMap (𝓞 K) K)) := by
  classical
  obtain ⟨⟨b, hb⟩, hbint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (𝓞 K)) (H.support.biUnion fun k ↦ (H.coeff k).coeffs)
  refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
  set s := algebraMap (𝓞 K) K b
  set f := MvPolynomial.map (σ := Fin r) (algebraMap (𝓞 K) K)
  have hCs : C s ∈ f.range := ⟨C b, by simp [f, s]⟩
  have hsq (k : ℕ) : C s * H.coeff k ∈ f.range := by
    rw [RingHom.mem_range, ← Set.mem_range, mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, hm, rfl⟩ := mem_coeffs_iff.1 hc
    have hm' := mem_support_iff.1 hm
    rw [coeff_C_mul] at hm' ⊢
    have hmk : (H.coeff k).coeff m ∈ (H.coeff k).coeffs :=
      mem_coeffs_iff.2 ⟨m, mem_support_iff.2 (right_ne_zero_of_mul hm'), rfl⟩
    have hk : k ∈ H.support := Polynomial.mem_support_iff.2 fun h ↦ by simp [h] at hmk
    obtain ⟨a, ha⟩ := hbint _ (Finset.mem_biUnion.2 ⟨k, hk, hmk⟩)
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro k
  rw [Polynomial.coeff_scaleRoots, ← RingHom.coe_range, SetLike.mem_coe]
  rcases lt_or_ge k H.natDegree with hk | hk
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hk
    rw [show H.natDegree - k = j + 1 by omega, pow_succ, mul_comm (C s ^ j), ← mul_assoc,
      mul_comm (H.coeff k)]
    exact mul_mem (hsq k) (pow_mem hCs j)
  · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
    rcases hk.lt_or_eq with hk | hk
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact zero_mem _
    · rw [← hk, hH.coeff_natDegree]
      exact one_mem _

variable [NumberField.Chebotarev.DensityInputs K]

open scoped NumberField in
/-- **Schinzel's Lemma 2 from the weak Hilbert property**: the form of
`POLY.MvPolynomial.exists_prime_forall_not_isRoot_map_eval` for a number field with the weak
Hilbert property for `r` parameters. Take a specialization `H(t₀, y)` irreducible over `K`; after
scaling its roots to make it integral, it has no root modulo infinitely many primes `𝔭` of
`𝓞_K` (`POLY.Polynomial.exists_notMem_forall_eval_notMem`, by Jordan's lemma and the Chebotarev
density theorem). For `t* ≡ t₀ (mod p)`, `p` a prime number in `𝔭`, a root of `H(t*, y)` in `K`
would give a root of `H(t₀, y)` modulo `𝔭`. -/
theorem WeakHilbertProperty.exists_prime_forall_not_isRoot_map_eval
    (hW : WeakHilbertProperty K r) {H : Polynomial (MvPolynomial (Fin r) K)} (hH : H.Monic)
    (hirr : Irreducible H) (hdeg : 1 < H.natDegree) {N : ℕ} (hN : N ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N ∧ ∃ b : Fin r → ℤ, ∀ t : Fin r → ℤ,
      (∀ i, t i ≡ b i [ZMOD p]) → ∀ z : K, ¬ (H.map (eval fun i ↦ (t i : K))).IsRoot z := by
  set A := 𝓞 K
  obtain ⟨t₀, ht₀⟩ := hW H hH hirr
  obtain ⟨b, hb, hlift⟩ := exists_scaleRoots_mem_lifts H hH
  set s := algebraMap A K b
  have hs : s ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb
  obtain ⟨P, hP, hPdeg, hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    ((Polynomial.monic_scaleRoots_iff _).2 hH)
  set F : (Fin r → ℤ) → Polynomial A := fun t ↦ P.map (eval fun i ↦ (t i : A))
  have hFm (t : Fin r → ℤ) : (F t).Monic := hPm.map _
  have hF (t : Fin r → ℤ) : (F t).map (algebraMap A K) =
      (H.map (eval fun i ↦ (t i : K))).scaleRoots s := by
    have hcomp : (algebraMap A K).comp (eval fun i ↦ (t i : A)) =
        (eval fun i ↦ (t i : K)).comp (MvPolynomial.map (algebraMap A K)) := by
      ext <;> simp [A, map_intCast]
    rw [Polynomial.map_map, hcomp, ← Polynomial.map_map, hP, Polynomial.map_scaleRoots _ _ _
      (by simp [hH.leadingCoeff]), eval_C]
  have hFdeg : 1 < (F t₀).natDegree := by
    rw [hPm.natDegree_map, hPdeg, Polynomial.natDegree_scaleRoots]
    exact hdeg
  obtain ⟨𝔭, hN𝔭, h𝔭⟩ := POLY.Polynomial.exists_notMem_forall_eval_notMem (hFm t₀)
    (by rw [hF]; exact POLY.Polynomial.irreducible_scaleRoots ht₀ hs) hFdeg
    (c := (N : A)) (Nat.cast_ne_zero.2 hN)
  obtain ⟨p, hp, hp𝔭⟩ := POLY.exists_prime_natCast_mem (P := 𝔭.asIdeal)
    (n := Ideal.absNorm 𝔭.asIdeal) (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact 𝔭.ne_bot)
    (Ideal.absNorm_mem _)
  refine ⟨p, hp, fun ⟨k, hk⟩ ↦ hN𝔭 ?_, t₀, fun t ht z hz ↦ ?_⟩
  · rw [hk, Nat.cast_mul]
    exact 𝔭.asIdeal.mul_mem_right _ hp𝔭
  have h1 : ((F t).map (algebraMap A K)).IsRoot (s * z) := by
    rw [hF, Polynomial.IsRoot, Polynomial.eval]
    exact Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) hz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (⟨F t, hFm t, by rw [← Polynomial.eval_map]; exact h1⟩ : IsIntegral A (s * z))
  have hw0 : (F t).eval w = 0 := IsFractionRing.injective A K (by
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hw]
    exact h1)
  have hmk : (Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i ↦ (t i : A)) =
      (Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i ↦ (t₀ i : A)) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ by simp) fun i ↦ ?_
    obtain ⟨k, hk⟩ := (ht i).symm.dvd
    simp only [RingHom.coe_comp, Function.comp_apply, eval_X, Ideal.Quotient.eq]
    rw [← Int.cast_sub, hk, Int.cast_mul, Int.cast_natCast]
    exact 𝔭.asIdeal.mul_mem_right _ hp𝔭
  have hkey (t' : Fin r → ℤ) : Ideal.Quotient.mk 𝔭.asIdeal ((F t').eval w) =
      (P.map ((Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i ↦ (t' i : A)))).eval
        (Ideal.Quotient.mk 𝔭.asIdeal w) := by
    conv_rhs => rw [← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  refine h𝔭 w (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [hkey, ← hmk, ← hkey, hw0, map_zero]

/-- The form of `POLY.MvPolynomial.holdsOnSubprogressions_forall_not_isRoot_of_irreducible` for a
field with the weak Hilbert property for `r` parameters. -/
theorem WeakHilbertProperty.holdsOnSubprogressions_forall_not_isRoot_of_irreducible
    (hW : WeakHilbertProperty K r)
    {H : Polynomial (MvPolynomial (Fin r) K)} (hH : H.Monic) (hirr : Irreducible H)
    (hdeg : 1 < H.natDegree) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      ∀ z : K, ¬ (H.map (eval fun i ↦ (t i : K))).IsRoot z := by
  intro a ha b
  obtain ⟨p, hp, hpa, b', h⟩ := hW.exists_prime_forall_not_isRoot_map_eval hH hirr hdeg
    (N := a) (by omega)
  obtain ⟨u, v, huv⟩ : IsCoprime (a : ℤ) p := Nat.isCoprime_iff_coprime.2
    (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa))
  refine ⟨a * p, Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) hp.ne_zero),
    dvd_mul_right _ _, fun i ↦ b i * v * p + b' i * u * a,
    fun i ↦ Int.modEq_iff_dvd.2 ⟨b i * u - b' i * u, by linear_combination (-b i) * huv⟩,
    fun t ht ↦ h t fun i ↦ ?_⟩
  refine ((ht i).of_dvd ⟨a, by push_cast; ring⟩).trans
    (Int.modEq_iff_dvd.2 ⟨b' i * v - b i * v, by linear_combination (-b' i) * huv⟩)

/-- The form of `POLY.MvPolynomial.holdsOnSubprogressions_forall_not_isRoot_map_eval` for a field
with the weak Hilbert property for `r` parameters. -/
theorem WeakHilbertProperty.holdsOnSubprogressions_forall_not_isRoot_map_eval
    (hW : WeakHilbertProperty K r)
    {H : Polynomial (MvPolynomial (Fin r) K)} (hH : H.Monic)
    (hroot : ∀ z : FractionRing (MvPolynomial (Fin r) K),
      ¬ (H.map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K)))).IsRoot z) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      ∀ z : K, ¬ (H.map (eval fun i ↦ (t i : K))).IsRoot z := by
  induction hn : H.natDegree using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  by_cases h1 : H = 1
  · exact holdsOnSubprogressions_true.mono fun t _ z ↦ by simp [h1]
  by_cases hirr : Irreducible H
  · refine hW.holdsOnSubprogressions_forall_not_isRoot_of_irreducible hH hirr ?_
    by_contra! hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h0
    · exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hH h0)
    · refine hroot (algebraMap _ _ (-H.coeff 0)) ?_
      rw [Polynomial.Monic.eq_X_add_C hH h0]
      simp
  obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ : ∃ f g, f.Monic ∧ g.Monic ∧ f * g = H ∧
      f.natDegree ≠ 0 ∧ g.natDegree ≠ 0 := by
    have := mt (Polynomial.Monic.irreducible_iff_natDegree hH).2 hirr
    push Not at this
    obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := this h1
    exact ⟨f, g, hf, hg, hfg, hf0, hg0⟩
  have hdeg : f.natDegree + g.natDegree = n := by rw [← hn, ← hfg, hf.natDegree_mul hg]
  have hfac (z : FractionRing (MvPolynomial (Fin r) K)) :
      ¬ (f.map (algebraMap _ _)).IsRoot z ∧ ¬ (g.map (algebraMap _ _)).IsRoot z := by
    have := hroot z
    rwa [← hfg, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero,
      not_or] at this
  refine ((ih _ (by omega) hf (fun z ↦ (hfac z).1) rfl).and
    (ih _ (by omega) hg (fun z ↦ (hfac z).2) rfl)).mono fun t ht z hz ↦ ?_
  rw [← hfg, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hz
  exact hz.elim (ht.1 z) (ht.2 z)

/-- The form of `POLY.MvPolynomial.holdsOnProgression_irreducible_map_eval` for a field with the
weak Hilbert property for `r` parameters. -/
theorem WeakHilbertProperty.holdsOnProgression_irreducible_map_eval
    (hW : WeakHilbertProperty K r) {F : Polynomial (MvPolynomial (Fin r) K)}
    (hF : Irreducible F) (hdeg : 0 < F.natDegree) :
    HoldsOnProgression fun t : Fin r → ℤ ↦ Irreducible (F.map (eval fun i ↦ (t i : K))) := by
  set A := MvPolynomial (Fin r) K
  let _ : NormalizedGCDMonoid A := Classical.arbitrary _
  have hF0 : F ≠ 0 := hF.ne_zero
  have hl : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hF0
  have hl' : algebraMap A (FractionRing A) F.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A _)).2 hl
  have hirr : Irreducible (F.integralNormalization.map (algebraMap A (FractionRing A))) := by
    rw [← Polynomial.integralNormalization_map _ _ hl',
      POLY.Polynomial.irreducible_integralNormalization_iff
        (Polynomial.map_ne_zero_iff (IsFractionRing.injective A _) |>.2 hF0)]
    exact (hF.isPrimitive hdeg.ne').irreducible_iff_irreducible_map_fraction_map.1 hF
  obtain ⟨R, hRm, hRK, hR⟩ :=
    POLY.Polynomial.exists_monic_resolvent (Polynomial.monic_integralNormalization hF0) hirr
  obtain ⟨Q, hQm, hQK, hQ⟩ := exists_monic_forall_not_isRoot_imp_eval_ne_zero hl
  obtain ⟨a, ha, b, h⟩ := (hW.holdsOnSubprogressions_forall_not_isRoot_map_eval (hRm.mul hQm)
    fun z hz ↦ by
      rw [Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero] at hz
      exact hz.elim (hRK z) (hQK z)).holdsOnProgression
  refine ⟨a, ha, b, fun t ht ↦ ?_⟩
  have hRQ (z : K) : ¬ (R.map (eval fun i ↦ (t i : K))).IsRoot z ∧
      ¬ (Q.map (eval fun i ↦ (t i : K))).IsRoot z := by
    have := h t ht z
    rwa [Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, not_or] at this
  have hlt := hQ _ fun z ↦ (hRQ z).2
  have := hR K _ fun z ↦ (hRQ z).1
  rwa [← Polynomial.integralNormalization_map _ _ hlt,
    POLY.Polynomial.irreducible_integralNormalization_iff] at this
  intro h0
  rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlt, h0,
    Polynomial.leadingCoeff_zero] at hlt
  exact hlt rfl

/-- The form of `POLY.MvPolynomial.holdsOnProgression_irreducible_specialize_one` for a field with
the weak Hilbert property for `r` parameters. -/
theorem WeakHilbertProperty.holdsOnProgression_irreducible_specialize_one
    (hW : WeakHilbertProperty K r) {F : MvPolynomial (Fin r ⊕ Fin 1) K}
    (hF : Irreducible F) (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin 1))) :
    HoldsOnProgression fun t : Fin r → ℤ ↦ Irreducible (specialize (fun i ↦ (t i : K)) F) := by
  set e := sumUniqueAlgEquiv (Fin r) (Fin 1) K
  have hdeg : 0 < (e F).natDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ hFx ⟨(e F).coeff 0, e.injective ?_⟩
    rw [sumUniqueAlgEquiv_rename_inl]
    exact (Polynomial.eq_C_of_natDegree_eq_zero h).symm
  obtain ⟨a, ha, b, h⟩ := hW.holdsOnProgression_irreducible_map_eval (hF.map e) hdeg
  refine ⟨a, ha, b, fun t ht ↦ ?_⟩
  beta_reduce
  rw [← MulEquiv.irreducible_iff (uniqueAlgEquiv K (Fin 1)), uniqueAlgEquiv_specialize]
  exact h t ht

/-- The form of `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_specialize_one` for a field
with the weak Hilbert property for `r` parameters. -/
theorem WeakHilbertProperty.holdsOnSubprogressions_irreducible_specialize_one
    (hW : WeakHilbertProperty K r)
    {F : MvPolynomial (Fin r ⊕ Fin 1) K} (hF : Irreducible F)
    (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin 1))) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (specialize (fun i ↦ (t i : K)) F) :=
  holdsOnSubprogressions_irreducible_specialize_of_holdsOnProgression
    (fun _ hG hGx ↦ hW.holdsOnProgression_irreducible_specialize_one hG hGx) hF hFx

/-- The form of `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map_eval` for a field with the
weak Hilbert property for `r` parameters. -/
theorem WeakHilbertProperty.holdsOnSubprogressions_irreducible_map_eval
    (hW : WeakHilbertProperty K r) {F : Polynomial (MvPolynomial (Fin r) K)}
    (hF : Irreducible F) (hdeg : 0 < F.natDegree) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (F.map (eval fun i ↦ (t i : K))) := by
  set e := sumUniqueAlgEquiv (Fin r) (Fin 1) K
  have hx : e.symm F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin 1)) := by
    rintro ⟨p, hp⟩
    have := congrArg e hp
    rw [sumUniqueAlgEquiv_rename_inl, AlgEquiv.apply_symm_apply] at this
    rw [← this, Polynomial.natDegree_C] at hdeg
    exact lt_irrefl 0 hdeg
  refine (hW.holdsOnSubprogressions_irreducible_specialize_one (hF.map e.symm) hx).mono
    fun t ht ↦ ?_
  rwa [← MulEquiv.irreducible_iff (uniqueAlgEquiv K (Fin 1)), uniqueAlgEquiv_specialize,
    AlgEquiv.apply_symm_apply] at ht

/-- The form of `POLY.MvPolynomial.holdsOnSubprogressions_eval_ne_zero` for a field with the weak
Hilbert property for `r` parameters. -/
theorem WeakHilbertProperty.holdsOnSubprogressions_eval_ne_zero
    (hW : WeakHilbertProperty K r) {F₀ : MvPolynomial (Fin r) K} (hF₀ : F₀ ≠ 0) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦ eval (fun i ↦ (t i : K)) F₀ ≠ 0 := by
  set G : MvPolynomial (Fin r ⊕ Fin 1) K := rename Sum.inl F₀ * X (Sum.inr 0) + 1
  have hG : sumUniqueAlgEquiv (Fin r) (Fin 1) K G =
      Polynomial.C F₀ * Polynomial.X + Polynomial.C 1 := by
    simp [G]
  have hirr : Irreducible G := by
    rw [← MulEquiv.irreducible_iff (sumUniqueAlgEquiv (Fin r) (Fin 1) K), hG]
    exact Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff
      (Polynomial.degree_linear hF₀) (by simpa using isRelPrime_one_left)
  have hx : G ∉ Set.range (rename Sum.inl) := by
    rintro ⟨p, hp⟩
    have := congrArg (fun q ↦ (sumUniqueAlgEquiv (Fin r) (Fin 1) K q).coeff 1) hp
    simp only [hG, sumUniqueAlgEquiv_rename_inl, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, ite_true, one_ne_zero, ite_false, add_zero] at this
    exact hF₀ this.symm
  refine (hW.holdsOnSubprogressions_irreducible_specialize_one hirr hx).mono fun t ht h0 ↦ ?_
  simp [G, h0] at ht

/-- The form of `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_specialize` for a field with
the weak Hilbert property for `r` parameters. -/
theorem WeakHilbertProperty.holdsOnSubprogressions_irreducible_specialize
    (hW : WeakHilbertProperty K r) {F : MvPolynomial (Fin r ⊕ Fin s) K}
    (hF : Irreducible F) (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin s))) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (specialize (fun i ↦ (t i : K)) F) := by
  set E := sumAlgEquivRight (Fin r) (Fin s) K
  have hdeg : 0 < (E F).totalDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ hFx ⟨(E F).coeff 0, E.injective ?_⟩
    rw [sumAlgEquivRight_rename_inl]
    exact (totalDegree_eq_zero_iff_eq_C.1 h).symm
  refine (holdsOnSubprogressions_irreducible_map (fun t ↦ eval fun i ↦ (t i : K))
    (fun _ hc ↦ hW.holdsOnSubprogressions_eval_ne_zero hc)
    (fun _ hg hdeg ↦ hW.holdsOnSubprogressions_irreducible_map_eval hg hdeg) (hF.map E) hdeg).mono
    fun t ht ↦ ?_
  rwa [map_eval_sumAlgEquivRight] at ht

end Reduction

section Induction

variable {K : Type*} [Field K] {r : ℕ}

/-- The weak Hilbert property holds for no parameters: the specialization is an isomorphism. -/
theorem weakHilbertProperty_zero : WeakHilbertProperty K 0 := by
  intro H _ hirr
  refine ⟨Fin.elim0, ?_⟩
  have : (eval fun i : Fin 0 ↦ ((Fin.elim0 i : ℤ) : K)) =
      ((isEmptyAlgEquiv K (Fin 0)).toRingEquiv : MvPolynomial (Fin 0) K →+* K) := by
    ext a
    · change eval (fun i : Fin 0 => ((Fin.elim0 i : ℤ) : K)) (C a) =
        (isEmptyAlgEquiv K (Fin 0)) (C a)
      rw [eval_C]
      exact ((isEmptyAlgEquiv K (Fin 0)).commutes a).symm
    · exact a.elim0
  rw [this, ← Polynomial.mapEquiv_apply, MulEquiv.irreducible_iff]
  exact hirr

/-- Polynomials in two variables as polynomials in one variable over polynomials in one
variable: `X 0` is the outer variable and `X 1` the inner one. -/
noncomputable def finTwoAlgEquiv (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial (Polynomial R) :=
  (finSuccEquiv R 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv R (Fin 1)))

/-- `finTwoAlgEquiv` commutes with ring homomorphisms of the coefficients. -/
theorem finTwoAlgEquiv_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin 2) R) :
    finTwoAlgEquiv S (map f p) = (finTwoAlgEquiv R p).map (Polynomial.mapRingHom f) := by
  have : (finTwoAlgEquiv S : MvPolynomial (Fin 2) S →+* _).comp (map f) =
      (Polynomial.mapRingHom (Polynomial.mapRingHom f)).comp (finTwoAlgEquiv R : _ →+* _) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · simp [finTwoAlgEquiv, finSuccEquiv_apply]
    · fin_cases i
      · simp [finTwoAlgEquiv, finSuccEquiv_X_zero]
      · have hS : finSuccEquiv S 1 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
        have hR : finSuccEquiv R 1 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
        simp [finTwoAlgEquiv, hS, hR]
  exact congr($this p)

variable [NumberField K] [NumberField.Chebotarev.DensityInputs K]

/-- The weak Hilbert property for `r + 1` parameters follows from Hilbert's irreducibility
theorem for `r` parameters and two variables, which rests on the weak Hilbert property for `r`
parameters, together with the weak Hilbert property for one parameter in the form of polynomials
in `K[t][y]`: specialize `t₂, …, t_{r+1}` keeping `H` irreducible in `K[t₁, y]`, then `t₁`. -/
theorem WeakHilbertProperty.succ (hW : WeakHilbertProperty K r)
    (h₁ : ∀ G : Polynomial (Polynomial K), G.Monic → Irreducible G →
      ∃ u : ℤ, Irreducible (G.map (Polynomial.evalRingHom (u : K)))) :
    WeakHilbertProperty K (r + 1) := by
  intro H hH hirr
  set R := MvPolynomial (Fin r) K
  set H₂ : Polynomial (Polynomial R) :=
    H.map (finSuccEquiv K r : MvPolynomial (Fin (r + 1)) K →+* Polynomial R)
  obtain ⟨F, hFH⟩ : ∃ F, finTwoAlgEquiv R F = H₂ := (finTwoAlgEquiv R).surjective H₂
  have hF : Irreducible F := by
    have : Irreducible H₂ := by simpa using hirr.map (Polynomial.mapAlgEquiv (finSuccEquiv K r))
    rw [← hFH] at this
    exact (MulEquiv.irreducible_iff (finTwoAlgEquiv R)).1 this
  have hH0 : H.natDegree ≠ 0 := fun h ↦ hirr.not_isUnit (by
    rw [Polynomial.eq_one_of_monic_natDegree_zero hH h]
    exact isUnit_one)
  have hF0 : 0 < F.totalDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ hH0 ?_
    obtain ⟨a, ha⟩ : ∃ a, F = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.1 h⟩
    have hC : H₂ = Polynomial.C (Polynomial.C a) := by
      rw [← hFH, ha, ← algebraMap_eq, AlgEquiv.commutes]
      rfl
    rw [← hH.natDegree_map (finSuccEquiv K r : MvPolynomial (Fin (r + 1)) K →+* Polynomial R)]
    exact (congrArg Polynomial.natDegree hC).trans (Polynomial.natDegree_C _)
  obtain ⟨a, -, c, hc⟩ := (holdsOnSubprogressions_irreducible_map
    (fun t : Fin r → ℤ ↦ eval fun i ↦ (t i : K))
    (fun _ h ↦ hW.holdsOnSubprogressions_eval_ne_zero h)
    (fun _ hg hd ↦ hW.holdsOnSubprogressions_irreducible_map_eval hg hd) hF hF0).holdsOnProgression
  set G := H₂.map (Polynomial.mapRingHom (eval fun i ↦ (c i : K)))
  have hG : Irreducible G := by
    have := (hc c fun i ↦ Int.ModEq.refl _).map (finTwoAlgEquiv K)
    rwa [finTwoAlgEquiv_map, hFH] at this
  obtain ⟨u, hu⟩ := h₁ G ((hH.map _).map _) hG
  refine ⟨Fin.cons u c, ?_⟩
  have hfun : (fun i ↦ (((Fin.cons u c : Fin (r + 1) → ℤ) i : ℤ) : K)) =
      (Fin.cons (u : K) fun i ↦ (c i : K) : Fin (r + 1) → K) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have : H.map (eval fun i ↦ (((Fin.cons u c : Fin (r + 1) → ℤ) i : ℤ) : K)) =
      G.map (Polynomial.evalRingHom (u : K)) := by
    simp only [G, H₂, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun q ↦ ?_
    rw [hfun, eval_eq_eval_mv_eval']
    rfl
  rwa [this]

end Induction

end MvPolynomial

namespace MvPolynomial

open _root_.MvPolynomial

section Theorem

variable {K : Type*} [Field K] [NumberField K] [NumberField.Chebotarev.DensityInputs K] {r s : ℕ}

variable (K) in
/-- The **weak Hilbert property** of a number field `K`, for every number `r` of parameters, by
induction on `r` from the case of one parameter
(`POLY.Polynomial.exists_irreducible_map_evalRingHom`). -/
theorem weakHilbertProperty (r : ℕ) : WeakHilbertProperty K r := by
  induction r with
  | zero => exact weakHilbertProperty_zero
  | succ r ih => exact ih.succ fun _ hG hirr ↦
      POLY.Polynomial.exists_irreducible_map_evalRingHom hG hirr

/-- **Schinzel's Lemma 2** over a number field `K`: let `H ∈ K[t₁, …, t_r][y]` be irreducible,
monic and of degree greater than one in `y`. For every positive integer `N` there are a prime
`p ∤ N` and `b ∈ ℤ^r` such that `H(t*, y)` has no root in `K` for every `t* ∈ ℤ^r` with
`t* ≡ b (mod p)`. Schinzel, Lemma 2, p. 299. The proof there counts points modulo primes of
degree one (Theorem F2, p. 504, the Lang–Weil estimate); here it rests on the weak Hilbert
property and the Chebotarev density theorem
(`POLY.MvPolynomial.WeakHilbertProperty.exists_prime_forall_not_isRoot_map_eval`). -/
theorem exists_prime_forall_not_isRoot_map_eval {H : Polynomial (MvPolynomial (Fin r) K)}
    (hH : H.Monic) (hirr : Irreducible H) (hdeg : 1 < H.natDegree) {N : ℕ} (hN : N ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ N ∧ ∃ b : Fin r → ℤ, ∀ t : Fin r → ℤ,
      (∀ i, t i ≡ b i [ZMOD p]) → ∀ z : K, ¬ (H.map (eval fun i ↦ (t i : K))).IsRoot z :=
  (weakHilbertProperty K r).exists_prime_forall_not_isRoot_map_eval hH hirr hdeg hN

/-- An irreducible monic `H ∈ K[t₁, …, t_r][y]` of degree greater than one in `y` has no root
in `K` after specialization on a subprogression of every progression: Schinzel's Lemma 2 with
`N = a` and the Chinese remainder theorem. -/
theorem holdsOnSubprogressions_forall_not_isRoot_of_irreducible
    {H : Polynomial (MvPolynomial (Fin r) K)} (hH : H.Monic) (hirr : Irreducible H)
    (hdeg : 1 < H.natDegree) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      ∀ z : K, ¬ (H.map (eval fun i ↦ (t i : K))).IsRoot z :=
  (weakHilbertProperty K r).holdsOnSubprogressions_forall_not_isRoot_of_irreducible hH hirr hdeg

/-- **Hilbert's irreducibility theorem for the absence of roots** over a number field `K`: if
`H ∈ K[t₁, …, t_r][y]` is monic and has no root in the field `K(t₁, …, t_r)`, then `H(t*, y)`
has no root in `K` for all `t*` on a subprogression of every progression. The irreducible monic
factors of `H` have degree greater than one, and the conditions for them are combined. -/
theorem holdsOnSubprogressions_forall_not_isRoot_map_eval
    {H : Polynomial (MvPolynomial (Fin r) K)} (hH : H.Monic)
    (hroot : ∀ z : FractionRing (MvPolynomial (Fin r) K),
      ¬ (H.map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K)))).IsRoot z) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      ∀ z : K, ¬ (H.map (eval fun i ↦ (t i : K))).IsRoot z :=
  (weakHilbertProperty K r).holdsOnSubprogressions_forall_not_isRoot_map_eval hH hroot

/-- **Hilbert's irreducibility theorem for one polynomial in one variable** over a number field
`K`: if `F ∈ K[t₁, …, t_r][x]` is irreducible and has positive degree in `x`, then there are an
integer `a ≥ 1` and `b ∈ ℤ^r` such that `F(t*, x)` is irreducible in `K[x]` for every
`t* ∈ ℤ^r` with `t* ≡ b (mod a)`. Schinzel, Theorem 46, p. 298, the case `h = s = 1` and
`F₀ = 1`; for `r = 1` this is Prasolov, Theorem 2.4.1, p. 65, with a progression. The integral
normalization of `F` is monic and irreducible over `K(t)`, so the resolvent reduction applies;
together with a polynomial whose roots detect the vanishing of the leading coefficient, the
theorem follows from the version for the absence of roots. -/
theorem holdsOnProgression_irreducible_map_eval {F : Polynomial (MvPolynomial (Fin r) K)}
    (hF : Irreducible F) (hdeg : 0 < F.natDegree) :
    HoldsOnProgression fun t : Fin r → ℤ ↦ Irreducible (F.map (eval fun i ↦ (t i : K))) :=
  (weakHilbertProperty K r).holdsOnProgression_irreducible_map_eval hF hdeg

/-- The case `s = 1` of the theorem for a single polynomial, with a progression. -/
theorem holdsOnProgression_irreducible_specialize_one {F : MvPolynomial (Fin r ⊕ Fin 1) K}
    (hF : Irreducible F) (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin 1))) :
    HoldsOnProgression fun t : Fin r → ℤ ↦ Irreducible (specialize (fun i ↦ (t i : K)) F) :=
  (weakHilbertProperty K r).holdsOnProgression_irreducible_specialize_one hF hFx

/-- The case `s = 1` of the theorem for a single polynomial, on subprogressions. -/
theorem holdsOnSubprogressions_irreducible_specialize_one
    {F : MvPolynomial (Fin r ⊕ Fin 1) K} (hF : Irreducible F)
    (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin 1))) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (specialize (fun i ↦ (t i : K)) F) :=
  (weakHilbertProperty K r).holdsOnSubprogressions_irreducible_specialize_one hF hFx

/-- An irreducible `F ∈ K[t₁, …, t_r][x]` of positive degree in `x` has irreducible
specializations `F(t*, x)` on a subprogression of every progression. -/
theorem holdsOnSubprogressions_irreducible_map_eval {F : Polynomial (MvPolynomial (Fin r) K)}
    (hF : Irreducible F) (hdeg : 0 < F.natDegree) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (F.map (eval fun i ↦ (t i : K))) :=
  (weakHilbertProperty K r).holdsOnSubprogressions_irreducible_map_eval hF hdeg

/-- A nonzero polynomial `F₀ ∈ K[t₁, …, t_r]` does not vanish on a subprogression of every
progression: `F₀ x + 1` is irreducible, and its specialization at a zero of `F₀` is `1`. -/
theorem holdsOnSubprogressions_eval_ne_zero {F₀ : MvPolynomial (Fin r) K} (hF₀ : F₀ ≠ 0) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦ eval (fun i ↦ (t i : K)) F₀ ≠ 0 :=
  (weakHilbertProperty K r).holdsOnSubprogressions_eval_ne_zero hF₀

/-- An irreducible polynomial in `K[t₁, …, t_r, x₁, …, x_s]` that is not a polynomial in the
`t` alone has irreducible specializations on a subprogression of every progression: Kronecker's
reduction to one variable `x`. -/
theorem holdsOnSubprogressions_irreducible_specialize {F : MvPolynomial (Fin r ⊕ Fin s) K}
    (hF : Irreducible F) (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin s))) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (specialize (fun i ↦ (t i : K)) F) :=
  (weakHilbertProperty K r).holdsOnSubprogressions_irreducible_specialize hF hFx

end Theorem

/-- **Hilbert's irreducibility theorem** over a number field `K`: let
`F₁, …, F_h ∈ K[t₁, …, t_r, x₁, …, x_s]` be irreducible, none of them a polynomial in the
`t` alone, and let `F₀ ∈ K[t₁, …, t_r]` be nonzero. Then there are an integer `a ≥ 1` and
`b ∈ ℤ^r` such that for every `t* ∈ ℤ^r` with `t* ≡ b (mod a)` one has `F₀(t*) ≠ 0` and every
`F_j(t*, x₁, …, x_s)` is irreducible in `K[x₁, …, x_s]`. Schinzel, Theorem 46, p. 298. -/
theorem exists_forall_irreducible_specialize {K : Type*} [Field K] [NumberField K] [NumberField.Chebotarev.DensityInputs K]
    {r s h : ℕ} (F : Fin h → MvPolynomial (Fin r ⊕ Fin s) K) (hF : ∀ j, Irreducible (F j))
    (hFx : ∀ j, F j ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin s)))
    (F₀ : MvPolynomial (Fin r) K) (hF₀ : F₀ ≠ 0) :
    ∃ a : ℕ, 1 ≤ a ∧ ∃ b : Fin r → ℤ, ∀ t : Fin r → ℤ, (∀ i, t i ≡ b i [ZMOD a]) →
      eval (fun i ↦ (t i : K)) F₀ ≠ 0 ∧
        ∀ j, Irreducible (specialize (fun i ↦ (t i : K)) (F j)) :=
  ((holdsOnSubprogressions_eval_ne_zero hF₀).and
    ((holdsOnSubprogressions_forall_mem Finset.univ fun j _ ↦
      holdsOnSubprogressions_irreducible_specialize (hF j) (hFx j)).mono
        fun _ ht j ↦ ht j (Finset.mem_univ j))).holdsOnProgression

end MvPolynomial

namespace Polynomial

open _root_.Polynomial

/-- **Hilbert's irreducibility theorem, one parameter and one variable**: over a number field
`K`, if `F ∈ K[t][x]` is irreducible and has positive degree in `x`, then the specialization
`F(t₀, x) ∈ K[x]` is irreducible for infinitely many integers `t₀`. Prasolov, Theorem 2.4.1,
p. 65 (over `ℚ`); Schinzel, Theorem 46, p. 298. -/
theorem infinite_setOf_irreducible_map_eval {K : Type*} [Field K] [NumberField K] [NumberField.Chebotarev.DensityInputs K]
    {F : K[X][X]} (hF : Irreducible F) (hdeg : 0 < F.natDegree) :
    {t₀ : ℤ | Irreducible (F.map (evalRingHom (t₀ : K)))}.Infinite := by
  let e₁ := MvPolynomial.sumUniqueAlgEquiv (Fin 1) (Fin 1) K
  let e₂ := mapAlgEquiv (R := K) (MvPolynomial.uniqueAlgEquiv K (Fin 1))
  have hG : e₁ ((e₁.trans e₂).symm F) =
      F.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm := by
    simp [e₂, mapAlgEquiv]
  have hx : (e₁.trans e₂).symm F ∉ Set.range (_root_.MvPolynomial.rename Sum.inl) := by
    rintro ⟨p, hp⟩
    have := congrArg (e₁.trans e₂) hp
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.trans_apply,
      MvPolynomial.sumUniqueAlgEquiv_rename_inl] at this
    simp [← this, e₂, mapAlgEquiv] at hdeg
  obtain ⟨a, ha, b, hab⟩ := MvPolynomial.exists_forall_irreducible_specialize (h := 1)
    (fun _ ↦ (e₁.trans e₂).symm F) (fun _ ↦ hF.map _) (fun _ ↦ hx) 1 one_ne_zero
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ b 0 + a * n)
    (fun m n hmn ↦ by simpa [Nat.one_le_iff_ne_zero.1 ha] using hmn) fun n ↦ ?_
  have := (hab (fun _ ↦ b 0 + a * n) fun i ↦ by fin_cases i; simp [Int.ModEq]).2 0
  rw [← MulEquiv.irreducible_iff (MvPolynomial.uniqueAlgEquiv K (Fin 1)),
    MvPolynomial.uniqueAlgEquiv_specialize, hG, map_map] at this
  have hcomp : (_root_.MvPolynomial.eval fun _ ↦ ((b 0 + a * n : ℤ) : K)).comp
      ((_root_.MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm : K[X] →+* MvPolynomial (Fin 1) K) =
      evalRingHom ((b 0 + a * n : ℤ) : K) := by
    ext <;> simp
  rwa [hcomp] at this

end Polynomial

end POLY

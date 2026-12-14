/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.IntegralNormalization

public import Mathlib.RingTheory.Ideal.GoingUp

/-!
# The resolvent reduction for Hilbert's irreducibility theorem

Let `A` be an integrally closed domain of characteristic zero with fraction field `K`, and let
`F ∈ A[x]` be monic and irreducible over `K`, of degree `n`, with roots `α₁, …, α_n` in a
splitting field `E`. For an integer `c`, the **subset-product resolvent**
`R(y) = ∏_S (y - ∏_{i ∈ S} (c - α_i))`, the product over the proper nonempty sub-multisets `S`
of the roots, has coefficients in `A`. For a suitable `c` the values `∏_{i ∈ S} (c - α_i)` are
pairwise distinct, and then `R` has no root in `K`: a root would be fixed by the Galois group,
so the factor `∏_{i ∈ S} (x - α_i)` of `F` would have coefficients in `K`. Conversely, if a
specialization `F_φ` of `F` under a ring homomorphism `φ : A →+* L` to a field factors with a
monic factor `G` of degree `d`, `0 < d < n`, then `G(c)` is a root of the specialization `R_φ`:
extending `φ` to the integral closure of `A` in `E` identifies the roots of `F_φ` with the
images of the `α_i`. Hence the irreducibility of `F_φ` follows from `R_φ` having no root in `L`.
This reduces Hilbert's irreducibility theorem to its statement for the absence of roots.

## Main definitions

* `POLY.Polynomial.subsetProdResolvent c n M`: the polynomial
  `∏_{0 < d < n} ∏_{S ≤ M, |S| = d} (y - ∏_{a ∈ S} (c - a))`.

## Main results

* `POLY.Polynomial.exists_ringHom_comp_algebraMap_eq`: a homomorphism from a domain to a field
  extends to an integral extension domain, with values in an algebraic closure.
* `POLY.Polynomial.irreducible_integralNormalization_iff`: over a field the integral
  normalization of a nonzero polynomial is irreducible exactly when the polynomial is.
* `POLY.Polynomial.separable_subsetProdResolvent`: the resolvent is separable when the products
  are pairwise distinct.
* `POLY.Polynomial.exists_monic_separable_resolvent` and `POLY.Polynomial.exists_monic_resolvent`:
  the resolvent reduction.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the reduction of irreducibility to the absence of zeros,
  there via Theorem 15; used in the proof of Theorem 46, p. 300).
-/

@[expose] public section

open Polynomial

namespace POLY.Polynomial

universe u v

variable {T U : Type*} [CommRing T] [CommRing U]

/-- The **subset-product resolvent** of a multiset `M` at `c`: the product of
`y - ∏_{a ∈ S} (c - a)` over the sub-multisets `S ≤ M` of cardinality `d`, `0 < d < n`, with
multiplicity. -/
noncomputable def subsetProdResolvent (c : T) (n : ℕ) (M : Multiset T) : T[X] :=
  ∏ d ∈ Finset.Ioo 0 n, ((M.powersetCard d).map fun S ↦ X - C (S.map (c - ·)).prod).prod

/-- The subset-product resolvent commutes with ring homomorphisms. -/
theorem map_subsetProdResolvent (f : T →+* U) (c : T) (n : ℕ) (M : Multiset T) :
    (subsetProdResolvent c n M).map f = subsetProdResolvent (f c) n (M.map f) := by
  simp [subsetProdResolvent, Polynomial.map_prod, Polynomial.map_multiset_prod,
    Multiset.powersetCard_map, Multiset.map_map, map_multiset_prod]

/-- The subset-product resolvent is monic. -/
theorem monic_subsetProdResolvent (c : T) (n : ℕ) (M : Multiset T) :
    (subsetProdResolvent c n M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- Over a domain, the roots of the subset-product resolvent are the products
`∏_{a ∈ S} (c - a)` over sub-multisets `S` with `0 < |S| < n`. -/
theorem isRoot_subsetProdResolvent_iff [IsDomain T] {c z : T} {n : ℕ} {M : Multiset T} :
    (subsetProdResolvent c n M).IsRoot z ↔
      ∃ d ∈ Finset.Ioo 0 n, ∃ S ∈ M.powersetCard d, z = (S.map (c - ·)).prod := by
  simp [subsetProdResolvent, IsRoot, eval_prod, eval_multiset_prod, Finset.prod_eq_zero_iff,
    Multiset.prod_eq_zero_iff, sub_eq_zero]

/-- The value at `c` of `∏_{a ∈ S} (X - a)` is `∏_{a ∈ S} (c - a)`. -/
theorem eval_prod_X_sub_C (c : T) (S : Multiset T) :
    (S.map fun a ↦ X - C a).prod.eval c = (S.map (c - ·)).prod := by
  simp [eval_multiset_prod, Multiset.map_map]

/-- Over an algebraically closed field, if a monic `G` of degree `d`, `0 < d < |N|`, divides
`∏_{a ∈ N} (X - a)`, then `G(c)` is a root of the subset-product resolvent of `N`. -/
theorem isRoot_subsetProdResolvent_eval {L : Type*} [Field L] [IsAlgClosed L] (c : L)
    {N : Multiset L} {G : L[X]} (hG : G.Monic) (hdvd : G ∣ (N.map fun a ↦ X - C a).prod)
    (h0 : 0 < G.natDegree) (hlt : G.natDegree < Multiset.card N) :
    (subsetProdResolvent c (Multiset.card N) N).IsRoot (G.eval c) := by
  have hroots : G.roots ≤ N := by
    simpa [roots_multiset_prod_X_sub_C] using roots.le_of_dvd
      (monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a).ne_zero hdvd
  have hG' := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hG
    IsAlgClosed.card_roots_eq_natDegree
  refine isRoot_subsetProdResolvent_iff.2 ⟨G.natDegree, Finset.mem_Ioo.2 ⟨h0, hlt⟩, G.roots,
    Multiset.mem_powersetCard.2 ⟨hroots, IsAlgClosed.card_roots_eq_natDegree⟩, ?_⟩
  rw [← eval_prod_X_sub_C, hG']

/-- In characteristic zero there is a natural number `c` for which the products
`∏_{a ∈ S} (c - a)` over the sub-multisets `S ≤ M` are pairwise distinct. -/
theorem exists_natCast_injOn_prod_sub {E : Type*} [Field E] [CharZero E] (M : Multiset E) :
    ∃ c : ℕ, ∀ S ∈ M.powerset, ∀ S' ∈ M.powerset,
      (S.map ((c : E) - ·)).prod = (S'.map ((c : E) - ·)).prod → S = S' := by
  classical
  let P : Multiset E → E[X] := fun S ↦ (S.map fun a ↦ X - C a).prod
  let B : Finset E := (M.powerset.toFinset ×ˢ M.powerset.toFinset).biUnion
    fun p ↦ (P p.1 - P p.2).roots.toFinset
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : E) ∉ B := by
    by_contra! h
    exact Set.infinite_univ (α := ℕ)
      ((B.finite_toSet.preimage Nat.cast_injective.injOn).subset fun n _ ↦ h n)
  refine ⟨c, fun S hS S' hS' h ↦ by_contra fun hne ↦ hc ?_⟩
  have hP : P S - P S' ≠ 0 := fun h0 ↦ hne <| by
    simpa [P, roots_multiset_prod_X_sub_C] using congrArg roots (sub_eq_zero.1 h0)
  refine Finset.mem_biUnion.2 ⟨(S, S'), by simp [hS, hS'], ?_⟩
  simp [P, hP, eval_prod_X_sub_C, h]

section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]

/-- A polynomial over a finite Galois extension `E/K` fixed by the Galois group has its
coefficients in `K`. -/
theorem mem_lifts_of_forall_map_eq {p : E[X]} (hp : ∀ σ : Gal(E/K), p.map (σ : E →+* E) = p) :
    p ∈ lifts (algebraMap K E) := by
  refine (lifts_iff_coeff_lifts p).2 fun i ↦ ?_
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_
  simpa using congrArg (·.coeff i) (hp σ)

omit [IsGalois K E] [FiniteDimensional K E] in
/-- The Galois group permutes the roots of a polynomial with coefficients in `A` that splits in
`E`. -/
theorem map_roots_map_algebraMap_eq {F : A[X]} (hsplit : (F.map (algebraMap A E)).Splits)
    (σ : Gal(E/K)) :
    (F.map (algebraMap A E)).roots.map σ = (F.map (algebraMap A E)).roots := by
  have : (F.map (algebraMap A E)).map (σ : E →+* E) = F.map (algebraMap A E) := by
    rw [map_map]
    congr 1
    ext a
    simp [IsScalarTower.algebraMap_apply A K E]
  have h := hsplit.roots_map_of_injective (σ : E →+* E).injective
  rw [this] at h
  exact h.symm

/-- If `F` is monic, irreducible over `K` and split in the Galois extension `E`, and the products
`∏_{a ∈ S} (c - a)` over sub-multisets of its roots are pairwise distinct, then a polynomial `R`
over `A` mapping to the subset-product resolvent of the roots has no root in `K`. -/
theorem not_isRoot_map_of_map_eq_subsetProdResolvent {F : A[X]} (hF : F.Monic)
    (hirr : Irreducible (F.map (algebraMap A K))) (hsplit : (F.map (algebraMap A E)).Splits)
    {c : ℕ} (hc : ∀ S ∈ (F.map (algebraMap A E)).roots.powerset,
      ∀ S' ∈ (F.map (algebraMap A E)).roots.powerset,
        (S.map ((c : E) - ·)).prod = (S'.map ((c : E) - ·)).prod → S = S')
    {R : A[X]} (hR : R.map (algebraMap A E) =
      subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots) (z : K) :
    ¬ (R.map (algebraMap A K)).IsRoot z := by
  set M := (F.map (algebraMap A E)).roots
  intro hz
  have hzE : (subsetProdResolvent (c : E) F.natDegree M).IsRoot (algebraMap K E z) := by
    have : R.map (algebraMap A E) = (R.map (algebraMap A K)).map (algebraMap K E) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [← hR, this]
    exact (isRoot_map_iff (algebraMap K E).injective).2 hz
  obtain ⟨d, hd, S, hS, hzS⟩ := isRoot_subsetProdResolvent_iff.1 hzE
  obtain ⟨hSM, hSd⟩ := Multiset.mem_powersetCard.1 hS
  have hfix : ∀ σ : Gal(E/K), S.map σ = S := fun σ ↦ by
    refine hc _ (Multiset.mem_powerset.2 ?_) S (Multiset.mem_powerset.2 hSM) ?_
    · exact (Multiset.map_le_map hSM).trans_eq (map_roots_map_algebraMap_eq hsplit σ)
    · have := congrArg σ hzS
      rw [AlgEquiv.commutes, map_multiset_prod, Multiset.map_map] at this
      rw [← hzS, this, Multiset.map_map]
      simp
  set G := (S.map fun a ↦ X - C a).prod with hG
  have hGm : G.Monic := monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  obtain ⟨g, hgG, hgdeg, hgm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_forall_map_eq fun σ ↦ calc
      G.map (σ : E →+* E) = ((S.map σ).map fun a ↦ X - C a).prod := by
        simp [hG, Polynomial.map_multiset_prod, Multiset.map_map]
      _ = G := by rw [hfix σ]) hGm
  have hdvd : g ∣ F.map (algebraMap A K) := by
    rw [← map_dvd_map' (algebraMap K E), hgG, map_map, ← IsScalarTower.algebraMap_eq,
      hsplit.eq_prod_roots_of_monic (hF.map _)]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hSM)
  have hgd : g.natDegree = d := by
    rw [hgdeg, natDegree_multiset_prod_X_sub_C_eq_card, hSd]
  rcases hirr.dvd_iff.1 hdvd with hu | ha
  · have := natDegree_eq_zero_of_isUnit hu
    exact (Finset.mem_Ioo.1 hd).1.ne' (hgd ▸ this)
  · have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)
    rw [hF.natDegree_map, hgd] at this
    exact (Finset.mem_Ioo.1 hd).2.ne' this

end Galois

/-- A ring homomorphism `φ` from a domain `A` to a field `K'` extends, with values in an algebraic
closure of `K'`, to every domain `C` integral over `A` and containing it: take a prime of `C`
lying over the kernel of `φ` and embed the residue domain into the algebraic closure. -/
theorem exists_ringHom_comp_algebraMap_eq {A C K' : Type*} [CommRing A] [IsDomain A] [CommRing C]
    [IsDomain C]
    [Algebra A C] [Algebra.IsIntegral A C] (hinj : Function.Injective (algebraMap A C))
    [Field K'] (φ : A →+* K') :
    ∃ ψ : C →+* AlgebraicClosure K',
      ψ.comp (algebraMap A C) = (algebraMap K' (AlgebraicClosure K')).comp φ := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal C) (fun x hx ↦ by
      rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap A C)] at hx
      rw [hinj hx]; exact zero_mem _)
  set P := Q.comap (algebraMap A C)
  have hP : P = RingHom.ker φ := hQP
  let φ' : A ⧸ P →+* K' := Ideal.Quotient.lift P φ fun a ha ↦ by rwa [hP] at ha
  have hφ' : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a⟩ ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hP ▸ ha)
  have : P.IsPrime := hP ▸ inferInstance
  let ι := algebraMap K' (AlgebraicClosure K')
  let : Algebra (A ⧸ P) (AlgebraicClosure K') := (ι.comp φ').toAlgebra
  have : Module.IsTorsionFree (A ⧸ P) (AlgebraicClosure K') := .of_smul_eq_zero fun r m h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp_left fun h ↦ hφ' (ι.injective (by simpa [RingHom.algebraMap_toAlgebra] using h))
  have : Module.IsTorsionFree (A ⧸ P) (C ⧸ Q) := .of_smul_eq_zero fun r m h ↦ by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp_left fun h ↦ Ideal.algebraMap_quotient_injective (by simpa using h)
  let ψ₀ : C ⧸ Q →ₐ[A ⧸ P] AlgebraicClosure K' := IsAlgClosed.lift
  refine ⟨ψ₀.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  exact ψ₀.commutes (Ideal.Quotient.mk P a)

section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]

/-- The roots in `E` of a monic polynomial over `A` lie in the integral closure of `A` in `E`. -/
theorem exists_map_val_eq_roots {F : A[X]} (hF : F.Monic) :
    ∃ N : Multiset (integralClosure A E),
      N.map (algebraMap (integralClosure A E) E) = (F.map (algebraMap A E)).roots := by
  refine ⟨(F.map (algebraMap A E)).roots.attach.map fun a ↦ ⟨a.1, ?_⟩, ?_⟩
  · refine ⟨F, hF, ?_⟩
    have := (mem_roots'.1 a.2).2
    rwa [IsRoot, eval_map, ← aeval_def] at this
  · rw [Multiset.map_map]
    exact Multiset.attach_map_val _

/-- A monic polynomial over `A` that splits in `E` is the product of the factors `X - a` over its
roots in the integral closure of `A` in `E`. -/
theorem map_integralClosure_eq_prod {F : A[X]} (hF : F.Monic)
    (hsplit : (F.map (algebraMap A E)).Splits) {N : Multiset (integralClosure A E)}
    (hN : N.map (algebraMap (integralClosure A E) E) = (F.map (algebraMap A E)).roots) :
    F.map (algebraMap A (integralClosure A E)) = (N.map fun a ↦ X - C a).prod := by
  refine Polynomial.map_injective (algebraMap (integralClosure A E) E) Subtype.val_injective ?_
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_multiset_prod,
    Multiset.map_map, hsplit.eq_prod_roots_of_monic (hF.map _), ← hN, Multiset.map_map]
  simp [Function.comp_def]

/-- **Specialization.** Let `F` be monic of positive degree over a domain `A`, split in `E ⊇ A`,
and let `R` map to the subset-product resolvent at `c` of its roots. If the specialization of
`R` under `φ : A →+* L` has no root in the field `L`, then the specialization of `F` is
irreducible. -/
theorem irreducible_map_of_forall_not_isRoot [IsDomain A] {F : A[X]} (hF : F.Monic)
    (hn : F.natDegree ≠ 0) (hsplit : (F.map (algebraMap A E)).Splits)
    (hinj : Function.Injective (algebraMap A E)) {c : ℕ} {R : A[X]}
    (hR : R.map (algebraMap A E) =
      subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots)
    {L : Type*} [Field L] (φ : A →+* L) (h : ∀ z, ¬ (R.map φ).IsRoot z) :
    Irreducible (F.map φ) := by
  set B := integralClosure A E
  obtain ⟨N, hN⟩ := exists_map_val_eq_roots (E := E) hF
  have hcard : Multiset.card N = F.natDegree := by
    rw [← Multiset.card_map (algebraMap B E), hN, ← hsplit.natDegree_eq_card_roots,
      hF.natDegree_map]
  have hRB : R.map (algebraMap A B) = subsetProdResolvent (c : B) F.natDegree N :=
    Polynomial.map_injective (algebraMap B E) Subtype.val_injective (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hR, map_subsetProdResolvent,
        map_natCast, hN])
  have hinjB : Function.Injective (algebraMap A B) := fun a b hab ↦ hinj (by
    rw [IsScalarTower.algebraMap_apply A B E, hab, ← IsScalarTower.algebraMap_apply])
  obtain ⟨ψ, hψ⟩ := exists_ringHom_comp_algebraMap_eq hinjB φ
  set ι := algebraMap L (AlgebraicClosure L)
  have hFL : (F.map φ).map ι = ((N.map ψ).map fun a ↦ X - C a).prod := by
    rw [Polynomial.map_map, ← hψ, ← Polynomial.map_map, map_integralClosure_eq_prod hF hsplit hN,
      Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by simp)
  have hRL : (R.map φ).map ι =
      subsetProdResolvent (c : AlgebraicClosure L) F.natDegree (N.map ψ) := by
    rw [Polynomial.map_map, ← hψ, ← Polynomial.map_map, hRB, map_subsetProdResolvent, map_natCast]
  refine (hF.map φ).irreducible_iff_natDegree.2 ⟨fun h1 ↦ hn ?_, fun f g hf hg hfg ↦ ?_⟩
  · rw [← hF.natDegree_map φ, h1, natDegree_one]
  by_contra! hfg0
  have hdeg : f.natDegree + g.natDegree = F.natDegree := by
    rw [← hF.natDegree_map φ, ← hfg, hf.natDegree_mul hg]
  have hdvd : f.map ι ∣ ((N.map ψ).map fun a ↦ X - C a).prod := by
    rw [← hFL, ← hfg, Polynomial.map_mul]
    exact dvd_mul_right _ _
  have hroot := isRoot_subsetProdResolvent_eval (c : AlgebraicClosure L) (hf.map ι) hdvd
    (by rw [natDegree_map]; exact Nat.pos_of_ne_zero hfg0.1)
    (by rw [natDegree_map, Multiset.card_map, hcard]; omega)
  rw [Multiset.card_map, hcard, ← hRL, eval_map, ← map_natCast ι, eval₂_hom,
    isRoot_map_iff ι.injective] at hroot
  exact h _ hroot

end Integral

/-- For `A` integrally closed with fraction field `K` and `F` monic over `A` split in the Galois
extension `E` of `K`, the subset-product resolvent of the roots of `F` has coefficients in `A`:
they are integral over `A` and fixed by the Galois group. -/
theorem exists_monic_map_eq_subsetProdResolvent {A K E : Type*} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Field E] [Algebra A K] [IsFractionRing A K] [Algebra K E]
    [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E] {F : A[X]}
    (hF : F.Monic) (hsplit : (F.map (algebraMap A E)).Splits) (c : ℕ) :
    ∃ R : A[X], R.Monic ∧ R.map (algebraMap A E) =
      subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots := by
  obtain ⟨N, hN⟩ := exists_map_val_eq_roots (E := E) hF
  set P := subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots
  have hP : P = (subsetProdResolvent (c : integralClosure A E) F.natDegree N).map
      (algebraMap (integralClosure A E) E) := by
    rw [map_subsetProdResolvent, map_natCast, hN]
  have hfix : P ∈ lifts (algebraMap K E) := mem_lifts_of_forall_map_eq fun σ ↦ by
    rw [map_subsetProdResolvent, map_natCast]
    exact congrArg _ (map_roots_map_algebraMap_eq hsplit σ)
  have hlifts : P ∈ lifts (algebraMap A E) := by
    refine (lifts_iff_coeff_lifts _).2 fun i ↦ ?_
    obtain ⟨k, hk⟩ := (lifts_iff_coeff_lifts _).1 hfix i
    have hint : IsIntegral A (P.coeff i) := by
      rw [hP, coeff_map]
      exact ((subsetProdResolvent (c : integralClosure A E) F.natDegree N).coeff i).2
    rw [← hk] at hint
    obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
      ((isIntegral_algHom_iff (IsScalarTower.toAlgHom A K E) (algebraMap K E).injective).1 hint)
    exact ⟨a, by rw [← hk, IsScalarTower.algebraMap_apply A K E]⟩
  obtain ⟨R, hR, -, hRm⟩ := lifts_and_natDegree_eq_and_monic hlifts
    (monic_subsetProdResolvent _ _ _)
  exact ⟨R, hRm, hR⟩

/-- If the roots `M` are distinct and the products `∏_{a ∈ S} (c - a)` over the sub-multisets
`S ≤ M` are pairwise distinct, then the subset-product resolvent is separable. -/
theorem separable_subsetProdResolvent {E : Type*} [Field E] {c : E} (n : ℕ) {M : Multiset E}
    (hM : M.Nodup) (hc : ∀ S ∈ M.powerset, ∀ S' ∈ M.powerset,
      (S.map (c - ·)).prod = (S'.map (c - ·)).prod → S = S') :
    (subsetProdResolvent c n M).Separable := by
  classical
  set W := (Finset.Ioo 0 n).val.bind fun d ↦ (M.powersetCard d).map fun S ↦ (S.map (c - ·)).prod
  have hW : subsetProdResolvent c n M = (W.map fun a ↦ X - C a).prod := by
    rw [subsetProdResolvent, Finset.prod_eq_multiset_prod, Multiset.map_bind,
      Multiset.prod_bind]
    simp only [Multiset.map_map, Function.comp_def]
  have hsplit : (subsetProdResolvent c n M).Splits := by
    rw [hW]
    exact Splits.multisetProd fun f hf ↦ by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
      exact Splits.X_sub_C a
  rw [← nodup_roots_iff_of_splits (monic_subsetProdResolvent c n M).ne_zero hsplit, hW,
    roots_multiset_prod_X_sub_C]
  have hpow : ∀ {d S}, S ∈ M.powersetCard d → S ∈ M.powerset := fun hS ↦
    Multiset.mem_powerset.2 (Multiset.mem_powersetCard.1 hS).1
  refine Multiset.nodup_bind.2 ⟨fun d _ ↦ ?_, ?_⟩
  · exact (hM.powersetCard : (M.powersetCard d).Nodup).map_on fun S hS S' hS' h ↦
      hc S (hpow hS) S' (hpow hS') h
  · refine (Finset.Ioo 0 n).nodup.pairwise fun d _ d' _ hdd' ↦ Multiset.disjoint_left.2 ?_
    intro z hz hz'
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨S', hS', h⟩ := Multiset.mem_map.1 hz'
    have := hc S' (hpow hS') S (hpow hS) h
    rw [this] at hS'
    exact hdd' ((Multiset.mem_powersetCard.1 hS).2.symm.trans (Multiset.mem_powersetCard.1 hS').2)

/-- **The resolvent reduction, with separability.** Let `A` be an integrally closed domain of
characteristic zero and `F ∈ A[x]` monic and irreducible over the fraction field of `A`. There is
a monic `R ∈ A[y]`, separable and without a root over the fraction field, such that, for every
ring homomorphism `φ` from `A` to a field `L`, the specialization of `F` under `φ` is irreducible
whenever the specialization of `R` has no root in `L`. Schinzel, Section 1.9, Lemma 2, p. 77, in
the form used on p. 300. -/
theorem exists_monic_separable_resolvent {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CharZero A] {F : A[X]} (hF : F.Monic)
    (hirr : Irreducible (F.map (algebraMap A (FractionRing A)))) :
    ∃ R : A[X], R.Monic ∧ (R.map (algebraMap A (FractionRing A))).Separable ∧
      (∀ z : FractionRing A, ¬ (R.map (algebraMap A (FractionRing A))).IsRoot z) ∧
      ∀ (L : Type v) [Field L] (φ : A →+* L), (∀ z : L, ¬ (R.map φ).IsRoot z) →
        Irreducible (F.map φ) := by
  set K := FractionRing A
  set E := (F.map (algebraMap A K)).SplittingField
  have : IsGalois K E := IsGalois.of_separable_splitting_field hirr.separable
  have hsplit : (F.map (algebraMap A E)).Splits := by
    rw [IsScalarTower.algebraMap_eq A K E, ← Polynomial.map_map]
    exact SplittingField.splits _
  have hinj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  have : CharZero E := charZero_of_injective_algebraMap hinj
  have hn : F.natDegree ≠ 0 := by
    rw [← hF.natDegree_map (algebraMap A K)]
    exact (natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)).ne'
  obtain ⟨c, hc⟩ := exists_natCast_injOn_prod_sub (F.map (algebraMap A E)).roots
  obtain ⟨R, hRm, hR⟩ := exists_monic_map_eq_subsetProdResolvent (K := K) hF hsplit c
  have hsep : (R.map (algebraMap A K)).Separable := by
    rw [← separable_map (algebraMap K E), Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hR]
    refine separable_subsetProdResolvent _ (nodup_roots ?_) hc
    rw [IsScalarTower.algebraMap_eq A K E, ← Polynomial.map_map]
    exact hirr.separable.map
  exact ⟨R, hRm, hsep, not_isRoot_map_of_map_eq_subsetProdResolvent hF hirr hsplit hc hR,
    fun L _ φ h ↦ irreducible_map_of_forall_not_isRoot hF hn hsplit hinj hR φ h⟩

/-- **The resolvent reduction.** Let `A` be an integrally closed domain of characteristic zero and
`F ∈ A[x]` monic and irreducible over the fraction field of `A`. There is a monic `R ∈ A[y]`
without a root in the fraction field such that, for every ring homomorphism `φ` from `A` to a
field `L`, the specialization of `F` under `φ` is irreducible whenever the specialization of `R`
has no root in `L`. Schinzel, Section 1.9, Lemma 2, p. 77, in the form used on p. 300. -/
theorem exists_monic_resolvent {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CharZero A] {F : A[X]} (hF : F.Monic)
    (hirr : Irreducible (F.map (algebraMap A (FractionRing A)))) :
    ∃ R : A[X], R.Monic ∧
      (∀ z : FractionRing A, ¬ (R.map (algebraMap A (FractionRing A))).IsRoot z) ∧
      ∀ (L : Type v) [Field L] (φ : A →+* L), (∀ z : L, ¬ (R.map φ).IsRoot z) →
        Irreducible (F.map φ) := by
  obtain ⟨R, hRm, -, hR⟩ := exists_monic_separable_resolvent.{u, v} hF hirr
  exact ⟨R, hRm, hR⟩

/-- Over a field, the integral normalization of a nonzero polynomial `f` is irreducible exactly
when `f` is: it is `f` with its roots scaled by the leading coefficient, up to a constant. -/
theorem irreducible_integralNormalization_iff {L : Type*} [Field L] {f : L[X]} (hf : f ≠ 0) :
    Irreducible f.integralNormalization ↔ Irreducible f := by
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf
  let e : L[X] ≃* L[X] :=
    { toFun := (·.scaleRoots f.leadingCoeff)
      invFun := (·.scaleRoots f.leadingCoeff⁻¹)
      left_inv := fun p ↦ by simp [← scaleRoots_mul, hl]
      right_inv := fun p ↦ by simp [← scaleRoots_mul, hl]
      map_mul' := fun p q ↦ mul_scaleRoots_of_noZeroDivisors p q _ }
  rw [← irreducible_mul_isUnit (isUnit_C.2 (IsUnit.mk0 _ hl)),
    integralNormalization_mul_C_leadingCoeff]
  exact MulEquiv.irreducible_iff e

end POLY.Polynomial

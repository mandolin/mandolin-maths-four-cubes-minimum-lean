module

public import FourCubes.MinimumTableVariety
public import FourCubes.MinimumBranchDimension
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

namespace FourCubes.Minimum

attribute [local instance 2000] OreLocalization.instAlgebra

open MvPolynomial

/-- Source equations of a table map, with additional equations allowed
for a content level set. -/
noncomputable def minimumBranchIdeal {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (J : Ideal (MvPolynomial σ ℚ)) :
    Ideal (MvPolynomial σ ℚ) :=
  Ideal.map (aeval a).toRingHom minimumTableIdeal ⊔ J

/-- The prime components of the source of a table map form a finite set. -/
theorem minimum_branch_components_finite {σ : Type*} [Finite σ]
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (J : Ideal (MvPolynomial σ ℚ)) :
    (minimumBranchIdeal a J).minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing _ _

theorem eval_table_map {σ : Type*} (a : Fin 11 × Bool → MvPolynomial σ ℚ)
    (t : σ → ℚ) (P : MinimumTableAmbientRing) :
    (aeval a P).eval t = P.eval (fun i => (a i).eval t) := by
  have h : (eval t).comp (aeval a).toRingHom = eval (fun i => (a i).eval t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact DFunLike.congr_fun h P

/-- Each actual integer hit of a table value lies on a prime component
of the source ideal. -/
theorem minimum_table_hit_lies_on_component {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (J : Ideal (MvPolynomial σ ℚ))
    (t : σ → ℚ) (s : TestVariable → ℤ)
    (hJ : J ≤ RingHom.ker (eval t))
    (hhit : ∀ i : Fin 11 × Bool, (a i).eval t =
      (minimumTestRationalTable i.1 i.2).eval (fun k => (s k : ℚ))) :
    ∃ P ∈ (minimumBranchIdeal a J).minimalPrimes, P ≤ RingHom.ker (eval t) := by
  let I := RingHom.ker (eval t)
  letI : I.IsPrime := RingHom.ker_isPrime (eval t)
  have hA : Ideal.map (aeval a).toRingHom minimumTableIdeal ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro P hP
    change (aeval a P).eval t = 0
    rw [eval_table_map, show (fun i => (a i).eval t) = _ from funext hhit]
    exact (mem_minimum_table_ideal_iff P).mp hP s
  exact Ideal.exists_minimalPrimes_le (sup_le hA hJ)

/-- A component whose image is not dominant gives a proper closed
exceptional set in the test inputs, witnessed by a nonzero polynomial. -/
theorem minimum_nondominant_branch_obstruction {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ))
    (hP : minimumTableIdeal < Ideal.comap (aeval a).toRingHom P) :
    ∃ Q : MinimumOrdinaryPolynomial, Q ≠ 0 ∧
      ∀ (t : σ → ℚ) (s : TestVariable → ℤ), P ≤ RingHom.ker (eval t) →
        (∀ i : Fin 11 × Bool, (a i).eval t =
          (minimumTestRationalTable i.1 i.2).eval (fun k => (s k : ℚ))) →
        Q.eval (fun k => (s k : ℚ)) = 0 := by
  obtain ⟨g,hg,hgnot⟩ := SetLike.exists_of_lt hP
  refine ⟨minimumTablePolynomialMap g,?_,fun t s ht hhit => ?_⟩
  · intro hzero
    apply hgnot
    apply (mem_minimum_table_ideal_iff g).mpr
    intro s
    rw [← minimum_table_polynomial_eval,hzero,map_zero]
  · have h := ht hg
    change (aeval a g).eval t = 0 at h
    rw [eval_table_map, show (fun i => (a i).eval t) = _ from funext hhit] at h
    rwa [minimum_table_polynomial_eval]

abbrev MinimumBranchCoordinateRing {σ : Type*} (P : Ideal (MvPolynomial σ ℚ)) :=
  MvPolynomial σ ℚ ⧸ P

/-- The embedding of function fields associated with a dominant prime
component. Equality of the comap ideal with the target ideal is the
coordinate ring condition for dominance. -/
noncomputable def minimumDominantBranchEmbedding {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) :
    minimumRationalTableField →ₐ[ℚ] FractionRing (MinimumBranchCoordinateRing P) := by
  let q : MinimumTableCoordinateRing →ₐ[ℚ] MinimumBranchCoordinateRing P :=
    Ideal.quotientMapₐ P (aeval a) hdom.ge
  have hq : Function.Injective q := Ideal.quotientMap_injective' (H := hdom.ge) hdom.le
  let F := FractionRing (MinimumBranchCoordinateRing P)
  let i := IsScalarTower.toAlgHom ℚ (MinimumBranchCoordinateRing P) F
  let g := i.comp q
  have hg : Function.Injective g := by
    intro u v huv
    apply hq
    exact (IsFractionRing.injective (MinimumBranchCoordinateRing P) F) huv
  let e : FractionRing MinimumTableCoordinateRing →ₐ[ℚ] F :=
    IsFractionRing.liftAlgHom (K := FractionRing MinimumTableCoordinateRing) hg
  exact e.comp minimumTableCoordinateFunctionField.symm.toAlgHom

/-- The function field of an n-parameter component has transcendence
degree at most nine if n is at most nine, or if n is at most ten
and the component satisfies a nonzero source equation. -/
theorem minimum_branch_component_trdeg_le {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0)) :
    Algebra.trdeg ℚ (FractionRing (MinimumBranchCoordinateRing P)) ≤ 9 := by
  let a := Ideal.Quotient.mkₐ ℚ P
  have ha : Function.Surjective a := Ideal.Quotient.mk_surjective
  rcases hsize with hn | ⟨hn,Q,hQ,hQ₀⟩
  · exact (target_fraction_ring_trdeg_le a ha).trans (by exact_mod_cast hn)
  · have h : Algebra.trdeg ℚ (FractionRing (MinimumBranchCoordinateRing P)) < (10 : Cardinal) :=
      (target_fraction_ring_trdeg_lt a ha Q hQ₀ (Ideal.Quotient.eq_zero_iff_mem.mpr hQ)).trans_le
        (by exact_mod_cast hn)
    have hs : Order.succ (9 : Cardinal) = 10 := by
      calc
        _ = (9 : Cardinal) + 1 := Cardinal.succ_natCast 9
        _ = _ := by norm_num
    exact (Order.lt_succ_iff).mp (hs.symm ▸ h)

/-- For the source dimensions used in the lower bound, a dominant
component gives a finite extension of the actual table field. -/
theorem minimum_dominant_branch_embedding_finite {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0)) :
    letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
    FiniteDimensional minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)) := by
  let i := minimumDominantBranchEmbedding a P hdom
  exact @fractionRing_finite_of_trdeg_le ℚ minimumRationalTableField (MinimumBranchCoordinateRing P)
    _ _ _ _ _ _ _ i.toRingHom.toAlgebra (IsScalarTower.of_algHom i)
    9 minimum_rational_table_trdeg (minimum_branch_component_trdeg_le P hsize)

theorem minimum_dominant_branch_embedding_mk {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) (Q : MinimumTableAmbientRing) :
    minimumDominantBranchEmbedding a P hdom
      (minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
        (Ideal.Quotient.mk minimumTableIdeal Q))) =
      algebraMap (MinimumBranchCoordinateRing P) (FractionRing (MinimumBranchCoordinateRing P))
        (Ideal.Quotient.mk P (aeval a Q)) := by
  unfold minimumDominantBranchEmbedding
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  erw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

/-- On a component of generic degree one, every parameter coordinate
is a quotient of two target polynomials. The cross-multiplied
identities hold in the component coordinate ring. -/
theorem minimum_degree_one_branch_inverse {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ) (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)) = 1) :
    ∃ A D : Fin n → MinimumTableAmbientRing,
      ∀ i, D i ∉ minimumTableIdeal ∧ aeval a (A i) - aeval a (D i)*X i ∈ P := by
  let emb := minimumDominantBranchEmbedding a P hdom
  letI := emb.toRingHom.toAlgebra
  have hs : Function.Surjective emb := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdegree).2
  let R := MinimumBranchCoordinateRing P
  let F := FractionRing R
  let q := Ideal.Quotient.mk P
  let φ := algebraMap R F
  have hφ := IsFractionRing.injective R F
  have hrepr (i : Fin n) :
      ∃ A D : MinimumTableAmbientRing, D ∉ minimumTableIdeal ∧ aeval a A - aeval a D*X i ∈ P := by
    obtain ⟨x,hx⟩ := hs (φ (q (X i)))
    obtain ⟨u,v,hv,huv⟩ := IsFractionRing.div_surjective MinimumTableCoordinateRing
      (minimumTableCoordinateFunctionField.symm x)
    obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨D,rfl⟩ := Ideal.Quotient.mk_surjective v
    have hv0 : Ideal.Quotient.mk minimumTableIdeal D ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
    refine ⟨A,D,fun h => hv0 (Ideal.Quotient.eq_zero_iff_mem.mpr h),?_⟩
    have hnv : φ (q (aeval a D)) ≠ 0 := by
      rw [← minimum_dominant_branch_embedding_mk a P hdom D]
      intro h
      apply hv0
      apply (IsFractionRing.injective MinimumTableCoordinateRing (FractionRing MinimumTableCoordinateRing))
      apply minimumTableCoordinateFunctionField.injective
      apply emb.injective
      simpa only [map_zero, emb, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h
    have hrepr := congrArg (fun z => emb (minimumTableCoordinateFunctionField z)) huv
    simp only [map_div₀,AlgEquiv.apply_symm_apply] at hrepr
    change emb x = φ (q (X i)) at hx
    have hh : φ (q (aeval a A)) / φ (q (aeval a D)) = φ (q (X i)) := by
      simpa only [emb,minimum_dominant_branch_embedding_mk] using hrepr.trans hx
    have hm := (div_eq_iff hnv).mp hh
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hφ
    rw [map_sub,map_zero,map_mul,map_sub,map_mul,mul_comm (φ (q (aeval a D))),hm,sub_self]
  choose A D hAD using hrepr
  exact ⟨A,D,hAD⟩

/-- Every point of a degree-one component satisfies the inverse
cross-multiplication equations. -/
theorem minimum_branch_inverse_cross_at_point {σ : Type*}
    (a : Fin 11 × Bool → MvPolynomial σ ℚ) (P : Ideal (MvPolynomial σ ℚ))
    (t : σ → ℚ) (ht : P ≤ RingHom.ker (eval t))
    (A D : MinimumTableAmbientRing) (i : σ)
    (h : aeval a A - aeval a D*X i ∈ P) :
    A.eval (fun j => (a j).eval t) = D.eval (fun j => (a j).eval t)*t i := by
  have h' := ht h
  change (aeval a A - aeval a D*X i).eval t = 0 at h'
  rw [map_sub,map_mul,eval_X,eval_table_map,eval_table_map,sub_eq_zero] at h'
  exact h'

/-- A higher-degree dominant component has a primitive element whose
monic minimal polynomial remains irreducible of the same degree over
the ordinary test function field. -/
theorem minimum_high_degree_branch_polynomial {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0))
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      1 < Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P))) :
    ∃ (α : FractionRing (MinimumBranchCoordinateRing P)) (g : Polynomial minimumRationalTableField),
      g.Monic ∧ 1 < g.natDegree ∧
      g.eval₂ (minimumDominantBranchEmbedding a P hdom).toRingHom α = 0 ∧
      Irreducible (g.map (algebraMap minimumRationalTableField MinimumOrdinaryFunctionField)) ∧
      (g.map (algebraMap minimumRationalTableField MinimumOrdinaryFunctionField)).natDegree = g.natDegree := by
  let S := ↥minimumRationalTableField
  let F := FractionRing (MinimumBranchCoordinateRing P)
  let emb := minimumDominantBranchEmbedding a P hdom
  letI := emb.toRingHom.toAlgebra
  letI : FiniteDimensional S F := minimum_dominant_branch_embedding_finite a P hdom hsize
  obtain ⟨α,hα⟩ := Field.exists_primitive_element S F
  have hαint : IsIntegral S α := IsIntegral.of_finite S α
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq S α).mp hα
  have hm := minpoly.monic hαint
  have hi := minpoly.irreducible hαint
  refine ⟨α,minpoly S α,hm,?_,?_,monic_irreducible_map_minimum_rational_table _ hm hi⟩
  · exact hdeg.symm ▸ hdegree
  · exact minpoly.aeval S α

/-- If the pulled-back parameter coordinates of a dominant branch are
polynomials, then the branch has at least eleven parameter coordinates.
The equalities with the branch coordinates express the inverse chosen
in its function field. -/
theorem minimum_dominant_branch_polynomial_inverse_bound {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (inverse : Fin n → MinimumOrdinaryPolynomial)
    (hInv : ∀ i, ∃ w : minimumRationalTableField,
      (w : MinimumOrdinaryFunctionField) =
        algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (inverse i) ∧
      minimumDominantBranchEmbedding a P hdom w =
        algebraMap (MinimumBranchCoordinateRing P) (FractionRing (MinimumBranchCoordinateRing P))
          (Ideal.Quotient.mk P (X i))) :
    11 ≤ n := by
  choose w hw hwi using hInv
  let emb := minimumDominantBranchEmbedding a P hdom
  let R := MinimumBranchCoordinateRing P
  let F := FractionRing R
  let q := Ideal.Quotient.mkₐ ℚ P
  let i := IsScalarTower.toAlgHom ℚ R F
  have he : emb.comp (aeval w) = i.comp q := by
    ext j
    simp only [AlgHom.comp_apply, aeval_X, i, q, IsScalarTower.toAlgHom_apply]
    erw [Ideal.Quotient.mkₐ_eq_mk]
    exact hwi j
  have hpol (Q : MvPolynomial (Fin n) ℚ) :
      (((aeval w) Q : minimumRationalTableField) : MinimumOrdinaryFunctionField) =
        algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (aeval inverse Q) := by
    let inc := IsScalarTower.toAlgHom ℚ MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
    let incl : minimumRationalTableField →ₐ[ℚ] MinimumOrdinaryFunctionField :=
      @MinimumTableVarietyAux_ratAlgHomOfRingHom _ _ _ _ _ _
        (algebraMap (↥minimumRationalTableField) MinimumOrdinaryFunctionField)
    have h : incl.comp (aeval w) = inc.comp (aeval inverse) := by
      ext j
      simp only [AlgHom.comp_apply, aeval_X]
      exact hw j
    exact DFunLike.congr_fun h Q
  apply minimum_rational_table_inverse_requires_eleven_coordinates inverse
    (fun j => hw j ▸ (w j).property) (fun r k => a (r,k))
  intro r k
  let Z : MinimumTableAmbientRing := X (r,k)
  have hW : aeval w (a (r,k)) = minimumTableCoordinateFunctionField
      (algebraMap MinimumTableCoordinateRing _ (Ideal.Quotient.mk minimumTableIdeal Z)) := by
    apply emb.injective
    change emb (aeval w (a (r,k))) = emb (minimumTableCoordinateFunctionField
      (algebraMap MinimumTableCoordinateRing _ (Ideal.Quotient.mk minimumTableIdeal Z)))
    calc
      _ = i (q (a (r,k))) := DFunLike.congr_fun he (a (r,k))
      _ = _ := by
        simpa only [Z, aeval_X, emb, i, q, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk] using
          (minimum_dominant_branch_embedding_mk a P hdom Z).symm
  have h := (hpol (a (r,k))).symm.trans
    ((congrArg (fun z : minimumRationalTableField => (z : MinimumOrdinaryFunctionField)) hW).trans
      (minimum_table_coordinate_function_field_mk Z))
  apply (IsFractionRing.injective MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)
  simpa only [Z,minimumTablePolynomialMap,aeval_X] using h

end FourCubes.Minimum

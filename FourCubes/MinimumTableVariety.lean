module

public import FourCubes.MinimumRationalTableField
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace FourCubes.Minimum

attribute [local instance 2000] OreLocalization.instAlgebra

open MvPolynomial

def MinimumTableVarietyAux_ratAlgHomOfRingHom {A D : Type*}
    [Semiring A] [Semiring D] [Algebra ℚ A] [Algebra ℚ D]
    (f : A →+* D) : A →ₐ[ℚ] D :=
  { f with commutes' := fun c => f.map_rat_algebraMap c }

abbrev MinimumTableAmbientRing := MvPolynomial (Fin 11 × Bool) ℚ

/-- Substitute the actual rational table polynomials for the affine
target coordinates. -/
noncomputable def minimumTablePolynomialMap : MinimumTableAmbientRing →ₐ[ℚ] MinimumOrdinaryPolynomial :=
  aeval (fun i : Fin 11 × Bool => minimumTestRationalTable i.1 i.2)

noncomputable def MinimumTableVarietyAux_minimumTableFieldMap : MinimumTableAmbientRing →ₐ[ℚ] MinimumOrdinaryFunctionField :=
  (IsScalarTower.toAlgHom ℚ MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField).comp
    minimumTablePolynomialMap

/-- The ideal of the Zariski closure of the table image. -/
noncomputable def minimumTableIdeal : Ideal MinimumTableAmbientRing :=
  RingHom.ker MinimumTableVarietyAux_minimumTableFieldMap.toRingHom

instance minimumTableIdeal_isPrime : minimumTableIdeal.IsPrime :=
  RingHom.ker_isPrime MinimumTableVarietyAux_minimumTableFieldMap.toRingHom

abbrev MinimumTableCoordinateRing := MinimumTableAmbientRing ⧸ minimumTableIdeal

theorem minimum_table_polynomial_eval (P : MinimumTableAmbientRing) (s : TestVariable → ℚ) :
    (minimumTablePolynomialMap P).eval s =
      P.eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval s) := by
  have h : (eval s).comp minimumTablePolynomialMap.toRingHom =
      eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval s) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [minimumTablePolynomialMap]
    · intro i
      simp [minimumTablePolynomialMap]
  exact DFunLike.congr_fun h P

/-- The integer table inputs are Zariski dense in the target, in the
sense that they determine its defining ideal. -/
theorem mem_minimum_table_ideal_iff (P : MinimumTableAmbientRing) :
    P ∈ minimumTableIdeal ↔ ∀ s : TestVariable → ℤ,
      P.eval (fun i : Fin 11 × Bool => (minimumTestRationalTable i.1 i.2).eval
        (fun j => (s j : ℚ))) = 0 := by
  have hk : P ∈ minimumTableIdeal ↔ minimumTablePolynomialMap P = 0 := by
    change algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
        (minimumTablePolynomialMap P) = 0 ↔ minimumTablePolynomialMap P = 0
    exact map_eq_zero_iff _ (IsFractionRing.injective _ _)
  rw [hk]
  simp_rw [← minimum_table_polynomial_eval]
  constructor
  · intro h s
    rw [h,map_zero]
  · intro h
    apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℚ))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro s hs
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_range] at hs
    choose z hz using hs
    rw [map_zero, ← show (fun i => (z i : ℚ)) = s from funext hz]
    exact h z

theorem MinimumTableVarietyProof_minimum_table_field_map_aeval :
    MinimumTableVarietyAux_minimumTableFieldMap = aeval (fun i : Fin 11 × Bool =>
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTestRationalTable i.1 i.2)) := by
  ext i
  simp [MinimumTableVarietyAux_minimumTableFieldMap,minimumTablePolynomialMap]

open scoped IntermediateField.algebraAdjoinAdjoin in
noncomputable def MinimumTableVarietyAux_minimumTableCoordinateFunctionFieldData :
    { f : FractionRing MinimumTableCoordinateRing ≃ₐ[ℚ] minimumRationalTableField //
      ∀ P : MinimumTableAmbientRing,
        ((f (algebraMap MinimumTableCoordinateRing _
          (Ideal.Quotient.mk minimumTableIdeal P))) : MinimumOrdinaryFunctionField) =
          algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap P) } := by
  let T : Set MinimumOrdinaryFunctionField := Set.range (fun i : Fin 11 × Bool =>
    algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTestRationalTable i.1 i.2))
  let A := Algebra.adjoin ℚ T
  let S := IntermediateField.adjoin ℚ T
  have hr : MinimumTableVarietyAux_minimumTableFieldMap.range = A := by
    rw [MinimumTableVarietyProof_minimum_table_field_map_aeval]
    exact (Algebra.adjoin_range_eq_range_aeval _ _).symm
  let e : MinimumTableCoordinateRing ≃ₐ[ℚ] A :=
    (Ideal.quotientKerEquivRange MinimumTableVarietyAux_minimumTableFieldMap).trans (Subalgebra.equivOfEq _ _ hr)
  let i : A →ₐ[ℚ] S :=
    @MinimumTableVarietyAux_ratAlgHomOfRingHom _ _ _ _ _ _ (algebraMap A S)
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun s : S => (s : MinimumOrdinaryFunctionField)) h
  let g := i.comp e.toAlgHom
  have hg : Function.Injective g := hi.comp e.injective
  let Q := FractionRing MinimumTableCoordinateRing
  let lift : Q →ₐ[ℚ] S := IsFractionRing.liftAlgHom (K := Q) hg
  have hs : Function.Surjective lift := by
    intro s
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A s
    obtain ⟨u,hu⟩ := e.surjective a
    obtain ⟨v,hv⟩ := e.surjective b
    refine ⟨algebraMap MinimumTableCoordinateRing Q u / algebraMap MinimumTableCoordinateRing Q v,?_⟩
    simp only [map_div₀, show ∀ z, lift (algebraMap MinimumTableCoordinateRing Q z) = g z
      from IsFractionRing.lift_algebraMap hg, g, AlgHom.comp_apply, AlgEquiv.coe_algHom, hu,hv]
    rfl
  let r : Q ≃+* S := RingEquiv.ofBijective lift.toRingHom ⟨lift.injective,hs⟩
  let u : FractionRing MinimumTableCoordinateRing ≃ₐ[ℚ] minimumRationalTableField :=
    @RationalTableAux.ratAlgEquivOfRingEquiv _ _ _ _ _ _ r
  refine ⟨u, fun P => ?_⟩
  have h := IsFractionRing.lift_algebraMap (K := Q) hg (Ideal.Quotient.mk minimumTableIdeal P)
  change lift (algebraMap _ Q (Ideal.Quotient.mk minimumTableIdeal P)) =
    g (Ideal.Quotient.mk minimumTableIdeal P) at h
  change ((lift (algebraMap _ Q (Ideal.Quotient.mk minimumTableIdeal P)) : S) :
    MinimumOrdinaryFunctionField) = _
  rw [h]
  rfl

/-- The fraction field of the target coordinate ring is the field
generated by the rational table components in the test function field. -/
noncomputable def minimumTableCoordinateFunctionField :
    FractionRing MinimumTableCoordinateRing ≃ₐ[ℚ] minimumRationalTableField :=
  MinimumTableVarietyAux_minimumTableCoordinateFunctionFieldData.val

theorem minimum_table_coordinate_function_field_mk (P : MinimumTableAmbientRing) :
    ((minimumTableCoordinateFunctionField (algebraMap MinimumTableCoordinateRing _
      (Ideal.Quotient.mk minimumTableIdeal P))) : MinimumOrdinaryFunctionField) =
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap P) :=
  MinimumTableVarietyAux_minimumTableCoordinateFunctionFieldData.property P

end FourCubes.Minimum

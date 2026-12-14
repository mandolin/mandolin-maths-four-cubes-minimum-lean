module

public import FourCubes.MinimumTestFunctionField

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

abbrev MinimumRationalFunctionFieldAux_E := Eisenstein.IntegerRing

abbrev MinimumOrdinaryPolynomial := MvPolynomial TestVariable ℚ
abbrev MinimumOrdinaryFunctionField := FractionRing MinimumOrdinaryPolynomial

/-- The ordinary rational shifted coordinate Vₖ/L. -/
noncomputable def minimumOrdinaryShiftedCoordinate (k : Fin 3) : MinimumOrdinaryFunctionField :=
  let inc := algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
  inc (map (Int.castRingHom ℚ) (minimumTestVOrdinary k)) /
    inc (map (Int.castRingHom ℚ) minimumTestLOrdinary)

noncomputable def MinimumRationalFunctionFieldAux_minimumOrdinaryPolynomialExtension (K : Type*) [Field K] [CharZero K] :
    MinimumOrdinaryPolynomial →+* FractionRing (MvPolynomial TestVariable K) :=
  (algebraMap (MvPolynomial TestVariable K) (FractionRing (MvPolynomial TestVariable K))).comp
    (map (Rat.castHom K))

theorem MinimumRationalFunctionFieldProof_minimum_ordinary_polynomial_extension_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective (MinimumRationalFunctionFieldAux_minimumOrdinaryPolynomialExtension K) :=
  (IsFractionRing.injective (MvPolynomial TestVariable K) (FractionRing (MvPolynomial TestVariable K))).comp
    (map_injective (Rat.castHom K) Rat.cast_injective)

/-- Extend the coefficients of the ordinary rational function field. -/
noncomputable def minimumOrdinaryFieldEmbedding (K : Type*) [Field K] [CharZero K] :
    MinimumOrdinaryFunctionField →+* FractionRing (MvPolynomial TestVariable K) :=
  IsFractionRing.lift (K := MinimumOrdinaryFunctionField) (MinimumRationalFunctionFieldProof_minimum_ordinary_polynomial_extension_injective K)

theorem minimum_ordinary_field_embedding_polynomial (K : Type*) [Field K] [CharZero K]
    (p : MinimumOrdinaryPolynomial) :
    minimumOrdinaryFieldEmbedding K (algebraMap _ MinimumOrdinaryFunctionField p) =
      algebraMap (MvPolynomial TestVariable K) (FractionRing (MvPolynomial TestVariable K))
        (map (Rat.castHom K) p) :=
  IsFractionRing.lift_algebraMap (MinimumRationalFunctionFieldProof_minimum_ordinary_polynomial_extension_injective K) p

/-- First pass from the independent conjugate slots to ordinary slots,
then include the result in the function field. -/
noncomputable def minimumOrdinaryFunctionInclude {K : Type*} [Field K] (ω : K) :
    MvPolynomial TestVariable K →ₐ[K] FractionRing (MvPolynomial TestVariable K) :=
  (IsScalarTower.toAlgHom K (MvPolynomial TestVariable K)
    (FractionRing (MvPolynomial TestVariable K))).comp
    { minimumOrdinarySubstitution ω with
      commutes' := fun c => eval₂Hom_C _ _ c }

theorem minimum_ordinary_function_include_injective {K : Type*} [Field K] (ω : K)
    (hω : ω ≠ ω^2) : Function.Injective (minimumOrdinaryFunctionInclude ω) :=
  (IsFractionRing.injective (MvPolynomial TestVariable K) (FractionRing (MvPolynomial TestVariable K))).comp
    (minimumOrdinarySubstitutionEquiv ω hω).injective

/-- The shifted coordinates after the ordinary change of variables
descend to rational functions with rational coefficients. -/
theorem minimum_ordinary_shifted_coordinate_image {K : Type*} [Field K] [CharZero K]
    (f : MinimumRationalFunctionFieldAux_E →+* K) (hf : Function.Injective f) (k : Fin 3) :
    minimumOrdinaryFieldEmbedding K (minimumOrdinaryShiftedCoordinate k) =
      minimumShiftedCoordinate (f QuadraticAlgebra.omega)
        (minimumOrdinaryFunctionInclude (f QuadraticAlgebra.omega)) k := by
  let ω := f QuadraticAlgebra.omega
  let inc := minimumOrdinaryFunctionInclude ω
  have hω : ω ≠ ω^2 := by
    simpa only [ω, map_pow] using hf.ne
      (show (QuadraticAlgebra.omega : MinimumRationalFunctionFieldAux_E) ≠ QuadraticAlgebra.omega^2 by decide)
  have hinc := minimum_ordinary_function_include_injective ω hω
  have hmap : (Rat.castHom K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
    apply RingHom.ext
    intro i
    exact map_intCast (Rat.castHom K) i
  simp only [minimumOrdinaryShiftedCoordinate, map_div₀, minimum_ordinary_field_embedding_polynomial,
    MvPolynomial.map_map, hmap, minimum_test_ordinary_L_over f, minimum_test_ordinary_V_over f]
  change inc (minimumShiftedNumerator ω k) / inc (minimumTestL K) = minimumShiftedCoordinate ω inc k
  have hne : inc (minimumTestL K) ≠ 0 :=
    (map_ne_zero_iff inc hinc).mpr (Finset.prod_ne_zero_iff.mpr
      (fun i _ => X_ne_zero (R := K) (Sum.inl i : TestVariable)))
  rw [minimumShiftedNumerator_image ω inc hinc k, ← map_prod inc, ← minimumTestL,
    mul_div_cancel_left₀ _ hne]

end FourCubes.Minimum

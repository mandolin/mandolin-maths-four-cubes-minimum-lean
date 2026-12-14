import Theorems.Thm_FourCubesStatement_sharp_parameters
import Theorems.Thm_TauCeti_tendsto_primeCount_univ_atTop
import Theorems.Thm_NumberField_Chebotarev_hasNaturalDensity_frobeniusPrimeSet

set_option autoImplicit false

open NumberField.Chebotarev

/-- Use the two upstream theorems already proved in the v4.33.1 environment. -/
theorem solution : FourCubesStatement.SharpParameters := by
  letI : DensityInputs ℚ := by
    refine ⟨TauCeti.tendsto_primeCount_univ_atTop ℚ, ?_⟩
    intro L _ _ _ _ C
    exact hasNaturalDensity_frobeniusPrimeSet (K := ℚ) (L := L) C
  exact FourCubesStatement.sharp_parameters

#print axioms solution

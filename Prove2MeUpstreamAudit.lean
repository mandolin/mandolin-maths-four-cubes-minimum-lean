import FourCubes.MinimumHilbertPrime
import Theorems.hex_04.hex_e0.Thm_TauCeti_tendsto_primeCount_univ_atTop

set_option autoImplicit false

namespace FourCubesProve2Me

open NumberField.Chebotarev

/-- The two platform inputs at the universes needed for the four-cube proof.
The prime count is imported from its accepted proof. The other argument uses
the full signature of the accepted Chebotarev theorem. -/
theorem sharp_parameters_from_chebotarev
    (hasDensity : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
      [Algebra K L] [IsGalois K L] (C : ConjClasses (L ≃ₐ[K] L)),
      NumberField.Set.HasNaturalDensity (frobeniusPrimeSet K L C)
        ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L))) :
    FourCubesStatement.SharpParameters := by
  letI : DensityInputs ℚ := by
    refine ⟨TauCeti.tendsto_primeCount_univ_atTop ℚ, ?_⟩
    intro L _ _ _ _ C
    exact hasDensity ℚ L C
  exact FourCubesStatement.sharp_parameters

#print axioms sharp_parameters_from_chebotarev
#print axioms FourCubes.Minimum.minimum_hilbert_prime_avoidance
#print axioms FourCubes.Minimum.minimum_coprime_value_density

end FourCubesProve2Me

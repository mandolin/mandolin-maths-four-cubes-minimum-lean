module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

open Filter IsDedekindDomain
open scoped NumberField Topology Pointwise

namespace NumberField.Chebotarev

universe u

/-- The two analytic inputs already proved in the Prove2Me v4.33.1 environment. -/
class DensityInputs (K : Type u) [Field K] [NumberField K] : Prop where
  primeCount_unbounded : Tendsto (TauCeti.primeCount K Set.univ) atTop atTop
  frobenius_density (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
      (C : ConjClasses (L ≃ₐ[K] L)) :
      NumberField.Set.HasNaturalDensity (frobeniusPrimeSet K L C)
        ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L))

theorem hia_infinite_frobeniusPrimeSet (K L : Type u) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] [DensityInputs K]
    (C : ConjClasses (L ≃ₐ[K] L)) : (frobeniusPrimeSet K L C).Infinite := by
  classical
  have hDensity := DensityInputs.frobenius_density (K := K) L C
  apply hDensity.infinite
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  haveI : Nonempty (ConjClasses.mk σ).carrier := ⟨⟨σ, ConjClasses.mem_carrier_mk⟩⟩
  have hpos : 0 < (Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card (L ≃ₐ[K] L) :=
    div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)
  exact hpos.ne'

/-- A representative of the selected conjugacy class acts as arithmetic Frobenius
at a prime above the chosen prime. The argument is taken from Tau Ceti. -/
theorem hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {P : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L}
    (h : P ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) :
    ∃ Q : P.asIdeal.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q.1 := by
  exact exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h

end NumberField.Chebotarev
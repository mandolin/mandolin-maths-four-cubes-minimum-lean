import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Topology.Algebra.Order.Field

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

private theorem primeCount_eq_card {K : Type u} [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) [DecidablePred (· ∈ S)] (x : ℝ) :
    TauCeti.primeCount K S x = ((TauCeti.primesLE K x).filter (· ∈ S)).card := by
  unfold TauCeti.primeCount TauCeti.primeSummatory TauCeti.summatory
  simp [Set.indicator_apply, Finset.sum_boole]

theorem hia_infinite_frobeniusPrimeSet (K L : Type u) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] [DensityInputs K]
    (C : ConjClasses (L ≃ₐ[K] L)) : (frobeniusPrimeSet K L C).Infinite := by
  classical
  let S := frobeniusPrimeSet K L C
  intro hS
  have hCount := DensityInputs.primeCount_unbounded (K := K)
  have hDensity := DensityInputs.frobenius_density (K := K) L C
  have hlarge : ∀ᶠ x in atTop, 0 ≤ TauCeti.primeCount K Set.univ x :=
    hCount.eventually_ge_atTop 0
  have hn (x : ℝ) : 0 ≤ TauCeti.primeCount K S x := by
    rw [primeCount_eq_card]
    positivity
  have hb (x : ℝ) : TauCeti.primeCount K S x ≤ hS.toFinset.card := by
    rw [primeCount_eq_card]
    exact_mod_cast Finset.card_le_card fun _ h =>
      hS.mem_toFinset.mpr (Finset.mem_filter.mp h).2
  have hzero : Tendsto (fun x : ℝ => TauCeti.primeCount K S x /
      TauCeti.primeCount K Set.univ x) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun x => (hS.toFinset.card : ℝ) / TauCeti.primeCount K Set.univ x)
    · filter_upwards [hlarge] with x hx using div_nonneg (hn x) hx
    · filter_upwards [hlarge] with x hx using div_le_div_of_nonneg_right (hb x) hx
    · exact tendsto_const_nhds.div_atTop hCount
  have hEq := tendsto_nhds_unique hDensity hzero
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  haveI : Nonempty (ConjClasses.mk σ).carrier := ⟨⟨σ, ConjClasses.mem_carrier_mk⟩⟩
  have hpos : 0 < (Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card (L ≃ₐ[K] L) :=
    div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)
  exact hpos.ne' hEq

/-- A representative of the selected conjugacy class acts as arithmetic Frobenius
at a prime above the chosen prime. The argument is taken from Tau Ceti. -/
theorem hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {P : HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L}
    (h : P ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)) :
    ∃ Q : P.asIdeal.primesOver (𝓞 L), IsArithFrobAt (𝓞 K) σ Q.1 := by
  obtain ⟨hur, hC⟩ := h
  let Q₀ : P.asIdeal.primesOver (𝓞 L) := Classical.choice inferInstance
  let _ : Q₀.1.IsPrime := Q₀.2.1
  let _ : Q₀.1.LiesOver P.asIdeal := Q₀.2.2
  let _ : Algebra.IsUnramifiedAt (𝓞 K) Q₀.1 := hur Q₀.1
  let σ₀ := arithFrobAt (𝓞 K) (L ≃ₐ[K] L) Q₀.1
  have hσ₀ : IsArithFrobAt (𝓞 K) σ₀ Q₀.1 := IsArithFrobAt.arithFrobAt _ _ _
  have hconj : IsConj σ₀ σ := ConjClasses.mk_eq_mk_iff_isConj.mp
    ((artinSymbol_eq_mk_of_isArithFrobAt P.asIdeal hur Q₀ σ₀ hσ₀).symm.trans hC)
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hconj
  exact ⟨Ideal.primesOver.mk P.asIdeal (τ • Q₀), hτ ▸ hσ₀.conj τ⟩

end NumberField.Chebotarev
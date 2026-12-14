module

public import FourCubes.MinimumDensity
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.IntegralNormalization

@[expose] public section

namespace FourCubes.Minimum

open Polynomial

theorem MinimumHilbertNormalizationProof_scaleRoots_eval_div {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    (p : K[X]) (z : K) :
    (p.scaleRoots a).eval z = a^p.natDegree * p.eval (z/a) := by
  have h := scaleRoots_eval_mul p (z/a) a
  rw [mul_div_cancel₀ _ ha] at h
  exact h

noncomputable def MinimumHilbertNormalizationAux_scaleRootsMulEquiv {K : Type*} [Field K] [Infinite K]
    (a : K) (ha : a ≠ 0) : K[X] ≃* K[X] where
  toFun p := p.scaleRoots a
  invFun p := p.scaleRoots a⁻¹
  left_inv p := by
    ext i
    simp only [coeff_scaleRoots,natDegree_scaleRoots,mul_assoc,← mul_pow,mul_inv_cancel₀ ha,
      one_pow,mul_one]
  right_inv p := by
    ext i
    simp only [coeff_scaleRoots,natDegree_scaleRoots,mul_assoc,← mul_pow,inv_mul_cancel₀ ha,
      one_pow,mul_one]
  map_mul' p q := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    apply Polynomial.funext
    intro x
    simp only [MinimumHilbertNormalizationProof_scaleRoots_eval_div ha,eval_mul,natDegree_mul' (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)),pow_add]
    ac_rfl

/-- A polynomial irreducible over the rational function field can be
made monic before specialization. Every specialized root of the old
polynomial yields a specialized root of the normalized one, even at
points where the old leading coefficient vanishes. -/
theorem normalize_hilbert_polynomial (Q : Polynomial MinimumOrdinaryPolynomial)
    (hQ : Irreducible (Q.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)))
    (hdeg : 1 < Q.natDegree) :
    Q.integralNormalization.Monic ∧ Irreducible Q.integralNormalization ∧
      Q.integralNormalization.natDegree = Q.natDegree ∧
      ∀ (s : TestVariable → ℚ) (z : ℚ), (Q.map (MvPolynomial.eval s)).eval z = 0 →
        ∃ y : ℚ, (Q.integralNormalization.map (MvPolynomial.eval s)).eval y = 0 := by
  let R := MinimumOrdinaryPolynomial
  let K := MinimumOrdinaryFunctionField
  let f := algebraMap R K
  letI : Infinite K := Infinite.of_injective (f.comp MvPolynomial.C)
    ((IsFractionRing.injective R K).comp (MvPolynomial.C_injective ..))
  have hQne : Q ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hfc : f Q.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective R K)).mpr (leadingCoeff_ne_zero.mpr hQne)
  have hmon := monic_integralNormalization hQne
  have hirK : Irreducible (Q.integralNormalization.map f) := by
    have hu : IsUnit (C (f Q.leadingCoeff)) := hfc.isUnit.map C
    rw [← irreducible_mul_isUnit hu,← map_C,← Polynomial.map_mul,
      integralNormalization_mul_C_leadingCoeff,map_scaleRoots _ _ _ hfc]
    exact hQ.map (MinimumHilbertNormalizationAux_scaleRootsMulEquiv _ hfc)
  exact ⟨hmon,hmon.irreducible_iff_irreducible_map_fraction_map.mpr hirK,
    natDegree_integralNormalization, fun s z hz => ⟨(MvPolynomial.eval s) Q.leadingCoeff * z, by
      rw [eval_map,integralNormalization_eval₂_leadingCoeff_mul (by omega),← eval_map,hz,mul_zero]⟩⟩

end FourCubes.Minimum

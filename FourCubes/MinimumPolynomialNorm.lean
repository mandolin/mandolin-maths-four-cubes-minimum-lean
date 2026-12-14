module

public import FourCubes.MinimumPairSumContent
public import FourCubes.MinimumCoverGcd
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section


namespace FourCubes.Minimum

/-- The reduced numerator of a quotient of two conjugate products is itself
a conjugate product up to a unit. Cancel a gcd between the numerator and the
conjugate of the denominator, together with its conjugate. -/
theorem associated_norm_of_relPrime_fraction {R : Type*} [CommRing R] [IsDomain R] [GCDMonoid R]
    (σ : R ≃+* R) (hσ : Function.Involutive σ) {a c x y : R}
    (hac : IsRelPrime a c) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0)
    (h : a*(y*σ y) = c*(x*σ x)) :
    ∃ u : R, Associated (u*σ u) a := by
  have hinv (b : R) : σ (σ b) = b := hσ b
  have hrel {s t : R} (hst : IsRelPrime s t) : IsRelPrime (σ s) (σ t) := by
    intro q hq₁ hq₂
    have he := hst (d := σ q) (by simpa only [hinv] using map_dvd σ hq₁)
      (by simpa only [hinv] using map_dvd σ hq₂)
    simpa only [hinv] using he.map σ
  obtain ⟨x',y',hx,hy,hgcd⟩ := extract_gcd x y
  let g := gcd x y
  change x = g*x' at hx
  change y = g*y' at hy
  have hg : g ≠ 0 := fun hzero => hx₀ (by rw [hx,hzero,zero_mul])
  have hx' : x' ≠ 0 := fun hzero => hx₀ (by rw [hx,hzero,mul_zero])
  have hy' : y' ≠ 0 := fun hzero => hy₀ (by rw [hy,hzero,mul_zero])
  have hxy := gcd_isUnit_iff_isRelPrime.mp hgcd
  have h' : a*(y'*σ y') = c*(x'*σ x') := by
    apply mul_left_cancel₀ (mul_ne_zero hg ((map_ne_zero_iff σ σ.injective).mpr hg))
    rw [hx,hy,map_mul,map_mul] at h
    linear_combination h
  obtain ⟨u,v,hu,hv,hdgcd⟩ := extract_gcd x' (σ y')
  let d := gcd x' (σ y')
  change x' = d*u at hu
  change σ y' = d*v at hv
  have hd : d ≠ 0 := fun hzero => hx' (by rw [hu,hzero,zero_mul])
  have hyv : y' = σ d * σ v := by
    have hh := congrArg σ hv
    simpa only [hinv,map_mul] using hh
  have huv := gcd_isUnit_iff_isRelPrime.mp hdgcd
  have huσv : IsRelPrime u (σ v) :=
    (hxy.of_dvd_left ⟨d,by rw [hu,mul_comm]⟩).of_dvd_right ⟨σ d,by rw [hyv,mul_comm]⟩
  have hred : IsRelPrime (u*σ u) (σ v*v) :=
    (huσv.mul_right huv).mul_left ((hrel huv).mul_right (by simpa only [hinv] using hrel huσv))
  have he : a*(σ v*v) = c*(u*σ u) := by
    apply mul_left_cancel₀ (mul_ne_zero hd ((map_ne_zero_iff σ σ.injective).mpr hd))
    rw [hu,hyv,map_mul,map_mul,hinv,hinv] at h'
    linear_combination h'
  refine ⟨u,associated_of_dvd_dvd ?_ ?_⟩
  · apply hred.dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_left _ _
  · apply hac.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right _ _


open MvPolynomial

abbrev MinimumPolynomialNormAux_K := MinimumRationalEisenstein

noncomputable def MinimumPolynomialNormAux_eisensteinConjugation (σ : Type*) :
    MvPolynomial σ MinimumPolynomialNormAux_K ≃+* MvPolynomial σ MinimumPolynomialNormAux_K :=
  mapEquiv σ (starRingAut (R := MinimumPolynomialNormAux_K))

private theorem eisenstein_conjugation_involutive {σ : Type*} :
    Function.Involutive (MinimumPolynomialNormAux_eisensteinConjugation σ) := by
  intro p
  apply MvPolynomial.ext
  intro m
  simp only [MinimumPolynomialNormAux_eisensteinConjugation,mapEquiv_apply,coeff_map]
  exact star_star _

noncomputable abbrev MinimumPolynomialNormAux_extendRationalCoefficients {σ : Type*} :
    MvPolynomial σ ℚ →+* MvPolynomial σ MinimumPolynomialNormAux_K :=
  map (algebraMap ℚ MinimumPolynomialNormAux_K)

private theorem extend_rational_coefficients_injective {σ : Type*} :
    Function.Injective (MinimumPolynomialNormAux_extendRationalCoefficients (σ := σ)) :=
  map_injective _ (algebraMap ℚ MinimumPolynomialNormAux_K).injective

private theorem eisenstein_conjugation_extends_rational {σ : Type*} (p : MvPolynomial σ ℚ) :
    MinimumPolynomialNormAux_eisensteinConjugation σ (MinimumPolynomialNormAux_extendRationalCoefficients p) = MinimumPolynomialNormAux_extendRationalCoefficients p := by
  apply MvPolynomial.ext
  intro m
  simp only [MinimumPolynomialNormAux_eisensteinConjugation,mapEquiv_apply,MinimumPolynomialNormAux_extendRationalCoefficients,coeff_map]
  change star (algebraMap ℚ MinimumPolynomialNormAux_K _) = algebraMap ℚ MinimumPolynomialNormAux_K _
  apply QuadraticAlgebra.ext <;> simp

private theorem rational_of_fixed_eisenstein_coefficient {c : MinimumPolynomialNormAux_K} (hc : star c = c) :
    algebraMap ℚ MinimumPolynomialNormAux_K c.re = c := by
  apply QuadraticAlgebra.ext
  · rfl
  · have h := congrArg QuadraticAlgebra.im hc
    simp only [QuadraticAlgebra.im_star] at h
    change 0 = c.im
    linarith

private theorem rational_of_fixed_eisenstein_polynomial {σ : Type*} {p : MvPolynomial σ MinimumPolynomialNormAux_K}
    (hp : MinimumPolynomialNormAux_eisensteinConjugation σ p = p) :
    ∃ q : MvPolynomial σ ℚ, MinimumPolynomialNormAux_extendRationalCoefficients q = p := by
  classical
  refine ⟨coordinatePolynomial false p,?_⟩
  unfold coordinatePolynomial
  simp only [MinimumPolynomialNormAux_extendRationalCoefficients,map_sum,map_monomial]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply rational_of_fixed_eisenstein_coefficient
  have hm := congrArg (fun q : MvPolynomial σ MinimumPolynomialNormAux_K => q.coeff m) hp
  simpa [MinimumPolynomialNormAux_eisensteinConjugation,coeff_map] using hm

private theorem rational_norm_polynomial {σ : Type*} (p : MvPolynomial σ MinimumPolynomialNormAux_K) :
    ∃ q : MvPolynomial σ ℚ, MinimumPolynomialNormAux_extendRationalCoefficients q = p*MinimumPolynomialNormAux_eisensteinConjugation σ p := by
  apply rational_of_fixed_eisenstein_polynomial
  rw [map_mul,eisenstein_conjugation_involutive p,mul_comm]

private theorem rational_relPrime_extends_eisenstein {σ : Type*} {a c : MvPolynomial σ ℚ}
    (hac : IsRelPrime a c) : IsRelPrime (MinimumPolynomialNormAux_extendRationalCoefficients a) (MinimumPolynomialNormAux_extendRationalCoefficients c) := by
  intro p hpa hpc
  obtain ⟨d,hd⟩ := rational_norm_polynomial p
  have hdiv (v : MvPolynomial σ ℚ) (hv : p ∣ MinimumPolynomialNormAux_extendRationalCoefficients v) : d ∣ v^2 := by
    obtain ⟨q,hq⟩ := hv
    obtain ⟨e,he⟩ := rational_norm_polynomial q
    refine ⟨e,extend_rational_coefficients_injective ?_⟩
    have h := congrArg (fun z => z*MinimumPolynomialNormAux_eisensteinConjugation σ z) hq
    rw [eisenstein_conjugation_extends_rational,map_mul] at h
    rw [map_pow,map_mul,hd,he,pow_two]
    exact h.trans (by ring)
  have hu := (hac.pow_left.pow_right : IsRelPrime (a^2) (c^2)) (hdiv a hpa) (hdiv c hpc)
  have hu' := hu.map MinimumPolynomialNormAux_extendRationalCoefficients
  rw [hd] at hu'
  exact isUnit_of_dvd_unit (dvd_mul_right _ _) hu'

noncomputable def MinimumPolynomialNormAux_eisensteinLinearForm {σ : Type*} (x y : MvPolynomial σ ℚ) :
    MvPolynomial σ MinimumPolynomialNormAux_K :=
  MinimumPolynomialNormAux_extendRationalCoefficients x + C (QuadraticAlgebra.omega : MinimumPolynomialNormAux_K)*MinimumPolynomialNormAux_extendRationalCoefficients y

private theorem eisenstein_linear_form_ne_zero {σ : Type*} {x y : MvPolynomial σ ℚ} (h : x+y ≠ 0) :
    MinimumPolynomialNormAux_eisensteinLinearForm x y ≠ 0 := by
  intro hz
  have hy : y = 0 := by
    ext m
    have hm := congrArg (fun p : MvPolynomial σ MinimumPolynomialNormAux_K => (p.coeff m).im) hz
    simpa [MinimumPolynomialNormAux_eisensteinLinearForm,MinimumPolynomialNormAux_extendRationalCoefficients,coeff_C_mul,coeff_map,
      QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.omega,QuadraticAlgebra.im_mul] using hm
  have hx : x = 0 := by
    apply extend_rational_coefficients_injective
    simpa [MinimumPolynomialNormAux_eisensteinLinearForm,hy] using hz
  exact h (by simp [hx,hy])

private theorem eisenstein_linear_form_norm {σ : Type*} (x y : MvPolynomial σ ℚ) :
    MinimumPolynomialNormAux_eisensteinLinearForm x y * MinimumPolynomialNormAux_eisensteinConjugation σ (MinimumPolynomialNormAux_eisensteinLinearForm x y) =
      MinimumPolynomialNormAux_extendRationalCoefficients (x^2-x*y+y^2) := by
  let ω : MinimumPolynomialNormAux_K := QuadraticAlgebra.omega
  have hsum : C ω + C (star ω) = (-1 : MvPolynomial σ MinimumPolynomialNormAux_K) := by
    rw [← C_add]
    have hw : ω + star ω = -1 := by
      apply QuadraticAlgebra.ext <;> norm_num [ω,QuadraticAlgebra.omega,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    rw [hw,map_neg,map_one]
  have hmul : C ω * C (star ω) = (1 : MvPolynomial σ MinimumPolynomialNormAux_K) := by
    rw [← C_mul]
    have hw : ω * star ω = 1 := by
      apply QuadraticAlgebra.ext <;> norm_num [ω,QuadraticAlgebra.omega,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    rw [hw,map_one]
  have hC : MinimumPolynomialNormAux_eisensteinConjugation σ (C ω) = C (star ω) := by simp [MinimumPolynomialNormAux_eisensteinConjugation]
  change (MinimumPolynomialNormAux_extendRationalCoefficients x + C ω*MinimumPolynomialNormAux_extendRationalCoefficients y) *
      MinimumPolynomialNormAux_eisensteinConjugation σ (MinimumPolynomialNormAux_extendRationalCoefficients x + C ω*MinimumPolynomialNormAux_extendRationalCoefficients y) = _
  rw [map_add,map_mul,hC,eisenstein_conjugation_extends_rational,eisenstein_conjugation_extends_rational,
    map_add,map_sub,map_pow,map_mul,map_pow]
  linear_combination (MinimumPolynomialNormAux_extendRationalCoefficients x * MinimumPolynomialNormAux_extendRationalCoefficients y)*hsum +
    (MinimumPolynomialNormAux_extendRationalCoefficients y)^2*hmul

/-- The relatively prime reduced pair sum in §5.2 is, up to a nonzero
rational constant, the norm of a polynomial with Eisenstein coefficients. -/
theorem reduced_pair_sum_polynomial_norm {σ : Type*} {x y z w g a c : MvPolynomial σ ℚ}
    (hg : g ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hac : IsRelPrime a c)
    (hcube : x^3+y^3+z^3+w^3 = 0)
    (hleft : x+y = g*a) (hright : z+w = -(g*c)) :
    ∃ k : ℚ, k ≠ 0 ∧ ∃ R : MvPolynomial σ MinimumPolynomialNormAux_K,
      MinimumPolynomialNormAux_extendRationalCoefficients a = C (algebraMap ℚ MinimumPolynomialNormAux_K k) * (R*MinimumPolynomialNormAux_eisensteinConjugation σ R) := by
  let B := MvPolynomial σ MinimumPolynomialNormAux_K
  letI : GCDMonoid B := UniqueFactorizationMonoid.toGCDMonoid _
  let f := MinimumPolynomialNormAux_extendRationalCoefficients (σ := σ)
  let τ := MinimumPolynomialNormAux_eisensteinConjugation σ
  have he : f a * (MinimumPolynomialNormAux_eisensteinLinearForm x y * τ (MinimumPolynomialNormAux_eisensteinLinearForm x y)) =
      f c * (MinimumPolynomialNormAux_eisensteinLinearForm z w * τ (MinimumPolynomialNormAux_eisensteinLinearForm z w)) := by
    rw [show τ = MinimumPolynomialNormAux_eisensteinConjugation σ from rfl,eisenstein_linear_form_norm,eisenstein_linear_form_norm]
    simpa only [map_mul] using congrArg f (reduced_pair_sum_norm_identity hg hcube hleft hright)
  obtain ⟨R,u,hu⟩ := associated_norm_of_relPrime_fraction τ eisenstein_conjugation_involutive
    (rational_relPrime_extends_eisenstein hac)
    (eisenstein_linear_form_ne_zero (hright ▸ neg_ne_zero.mpr (mul_ne_zero hg hc)))
    (eisenstein_linear_form_ne_zero (hleft ▸ mul_ne_zero hg ha)) he
  obtain ⟨k,hk,hku⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hku,mul_comm] at hu
  have hnorm : τ (R*τ R) = R*τ R := by
    rw [map_mul,show τ (τ R) = R from eisenstein_conjugation_involutive R,mul_comm]
  have hR : R*τ R ≠ 0 := fun hzero =>
    (map_ne_zero_iff f extend_rational_coefficients_injective).mpr ha (by rw [← hu,hzero,mul_zero])
  have hkfix : star k = k := by
    have h := congrArg τ hu
    rw [map_mul,hnorm,eisenstein_conjugation_extends_rational] at h
    have hC : τ (C k) = C (star k) := by simp [τ,MinimumPolynomialNormAux_eisensteinConjugation]
    rw [hC,← hu] at h
    exact C_injective σ MinimumPolynomialNormAux_K (mul_right_cancel₀ hR h)
  refine ⟨k.re,?_,R,?_⟩
  · intro h
    apply hk.ne_zero
    rw [← rational_of_fixed_eisenstein_coefficient hkfix,h,map_zero]
  · exact ((congrArg (fun t : MinimumPolynomialNormAux_K => C t * (R*τ R))
      (rational_of_fixed_eisenstein_coefficient hkfix)).trans hu).symm


/-- The norm identity in rational coefficient coordinates, ready for
clearing denominators and reducing at an inert prime. -/
theorem reduced_pair_sum_rational_norm {σ : Type*} {x y z w g a c : MvPolynomial σ ℚ}
    (hg : g ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hac : IsRelPrime a c)
    (hcube : x^3+y^3+z^3+w^3 = 0)
    (hleft : x+y = g*a) (hright : z+w = -(g*c)) :
    ∃ k : ℚ, k ≠ 0 ∧ ∃ A B : MvPolynomial σ ℚ, a = C k * (A^2-A*B+B^2) := by
  obtain ⟨k,hk,R,hR⟩ := reduced_pair_sum_polynomial_norm hg ha hc hac hcube hleft hright
  let A := coordinatePolynomial false R
  let B := coordinatePolynomial true R
  have hcoord : MinimumPolynomialNormAux_eisensteinLinearForm A B = R := by
    classical
    simp only [A,B,MinimumPolynomialNormAux_eisensteinLinearForm,MinimumPolynomialNormAux_extendRationalCoefficients,coordinatePolynomial,map_sum,
      map_monomial,Finset.mul_sum,C_mul_monomial,← Finset.sum_add_distrib,← map_add]
    conv_rhs => rw [R.as_sum]
    apply Finset.sum_congr rfl
    intro m _
    congr 1
    have h := QuadraticAlgebra.mk_eq_add_smul_omega (a := (-1 : ℚ)) (b := (-1 : ℚ))
      (R.coeff m).re (R.coeff m).im
    change algebraMap ℚ MinimumPolynomialNormAux_K (R.coeff m).re +
      QuadraticAlgebra.omega * algebraMap ℚ MinimumPolynomialNormAux_K (R.coeff m).im = R.coeff m
    rw [mul_comm QuadraticAlgebra.omega]
    simpa only [Algebra.smul_def] using h.symm
  refine ⟨k,hk,A,B,extend_rational_coefficients_injective ?_⟩
  rw [map_mul,map_C,← eisenstein_linear_form_norm,hcoord]
  exact hR

end FourCubes.Minimum

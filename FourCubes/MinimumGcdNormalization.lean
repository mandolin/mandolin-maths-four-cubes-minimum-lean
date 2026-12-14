module

public import FourCubes.MinimumCoverGcd
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

abbrev MinimumGcdNormalizationAux_E := Eisenstein.IntegerRing

section FractionCoefficients

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- A nonzero scalar clears all the coefficient denominators of a
multivariate polynomial. -/
theorem mvPolynomial_clear_denominator (p : MvPolynomial σ K) :
    ∃ c : R, c ≠ 0 ∧ ∃ q : MvPolynomial σ R,
      map (algebraMap R K) q = C (algebraMap R K c)*p := by
  classical
  let s := p.support
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) s p.coeff
  choose a ha using hc
  refine ⟨c, mem_nonZeroDivisors_iff_ne_zero.mp c.property,
    ∑ n ∈ s.attach, monomial n.val (a n.val n.property), ?_⟩
  have he (n : s) : algebraMap R K (a n.val n.property) =
      algebraMap R K (c : R) * p.coeff n.val := by
    simpa only [Algebra.smul_def] using ha n.val n.property
  simp only [map_sum, map_monomial, he, ← C_mul_monomial]
  rw [← Finset.mul_sum, Finset.sum_attach s (fun n => monomial n (p.coeff n)), ← p.as_sum]

/-- Every common divisor after extension to the fraction field divides
the image of the integral gcd. Clearing denominators of the divisor
and both quotients gives a common divisor of two common multiples. -/
theorem mvPolynomial_fraction_common_divisor [GCDMonoid (MvPolynomial σ R)]
    (A B : MvPolynomial σ R) (d : MvPolynomial σ K)
    (hA : d ∣ map (algebraMap R K) A) (hB : d ∣ map (algebraMap R K) B) :
    d ∣ map (algebraMap R K) (gcd A B) := by
  let f := algebraMap R K
  obtain ⟨u,hu⟩ := hA
  obtain ⟨v,hv⟩ := hB
  obtain ⟨c,hc,d₀,hd₀⟩ := mvPolynomial_clear_denominator (R := R) d
  obtain ⟨s,hs,u₀,hu₀⟩ := mvPolynomial_clear_denominator (R := R) u
  obtain ⟨t,ht,v₀,hv₀⟩ := mvPolynomial_clear_denominator (R := R) v
  change map f A = d*u at hu
  change map f B = d*v at hv
  change map f d₀ = C (f c)*d at hd₀
  change map f u₀ = C (f s)*u at hu₀
  change map f v₀ = C (f t)*v at hv₀
  let m : MvPolynomial σ R := C (c*s*t)
  have inj := map_injective (σ := σ) f (IsFractionRing.injective R K)
  have hmA : d₀ ∣ m*A := by
    refine ⟨C t*u₀, inj ?_⟩
    simp only [m, map_mul, map_C, hu, hd₀, hu₀]
    ring
  have hmB : d₀ ∣ m*B := by
    refine ⟨C s*v₀, inj ?_⟩
    simp only [m, map_mul, map_C, hv, hd₀, hv₀]
    ring
  have h := map_dvd (map f) ((dvd_gcd hmA hmB).trans (gcd_mul_left' m A B).dvd)
  have hne {a : R} (ha : a ≠ 0) : f a ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective R K)).mpr ha
  have hc' : IsUnit (C (f c) : MvPolynomial σ K) := (hne hc).isUnit.map C
  have hm' : IsUnit (map f m) := by
    rw [show m = C (c*s*t) from rfl, map_C]
    exact (hne (mul_ne_zero (mul_ne_zero hc hs) ht)).isUnit.map C
  rw [hd₀, map_mul, hc'.mul_left_dvd, hm'.dvd_mul_left] at h
  exact h

end FractionCoefficients

/-- The integral gcd used in §5.1 and the specified test table entry
differ by a nonzero scalar after passing to the coefficient field. -/
theorem minimum_test_gcd_scalar {K : Type*} [Field K] [Algebra MinimumGcdNormalizationAux_E K] [IsFractionRing MinimumGcdNormalizationAux_E K]
    (r : Fin 11) :
    ∃ c : K, c ≠ 0 ∧
      map (algebraMap MinimumGcdNormalizationAux_E K) (minimumSelectedGcd minimumTestH r) =
        C c * minimumTestCanonicalGcd (algebraMap MinimumGcdNormalizationAux_E K) r := by
  let f := algebraMap MinimumGcdNormalizationAux_E K
  let p := minimumSelectPair (C (QuadraticAlgebra.omega : MinimumGcdNormalizationAux_E)) (minimumGcdRow r) minimumTestH
  letI : GCDMonoid (MvPolynomial TestVariable MinimumGcdNormalizationAux_E) := UniqueFactorizationMonoid.toGCDMonoid _
  let d := minimumTestCanonicalGcd f r
  let G := map f (gcd p.1 p.2)
  have h := minimumSelectPair_map (map f : MvPolynomial TestVariable MinimumGcdNormalizationAux_E →+* MvPolynomial TestVariable K)
    (C (QuadraticAlgebra.omega : MinimumGcdNormalizationAux_E)) (minimumGcdRow r) minimumTestH
  have hpair : (map f p.1, map f p.2) = minimumTestRow f r := by
    simpa only [map_C, minimumTestRow, minimumTestHOver, p] using h
  have hA : map f p.1 = (minimumTestRow f r).1 := congrArg Prod.fst hpair
  have hB : map f p.2 = (minimumTestRow f r).2 := congrArg Prod.snd hpair
  have hcanon := minimum_test_canonical_common_divisors f (IsFractionRing.injective MinimumGcdNormalizationAux_E K) r
  have h1 : G ∣ d := (hcanon G).mp
    ⟨hA ▸ map_dvd (map f) (gcd_dvd_left p.1 p.2), hB ▸ map_dvd (map f) (gcd_dvd_right p.1 p.2)⟩
  obtain ⟨hdA,hdB⟩ := (hcanon d).mpr dvd_rfl
  have h2 : d ∣ G := mvPolynomial_fraction_common_divisor p.1 p.2 d (hA.symm ▸ hdA) (hB.symm ▸ hdB)
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd h2 h1
  obtain ⟨c,hc,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  refine ⟨c,hc.ne_zero,?_⟩
  change G = C c * d
  rw [← hu, he, mul_comm]

abbrev MinimumGcdNormalizationAux_TestField := FractionRing MinimumGcdNormalizationAux_E

private theorem eval_mapped_point {R K σ : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (s : σ → R) (p : MvPolynomial σ R) :
    eval (f ∘ s) (map f p) = f (eval s p) :=
  (eval_map f _ _).trans (eval₂_comp f s p).symm

set_option maxHeartbeats 500000 in
/-- Normalize the finite family from §5.1 to the actual eleven test
table entries, and split each entry in the rational basis 1, ω. -/
theorem finite_minimum_cover_canonical_family_on_open {σ : Type*}
    (q : Quadruple (MvPolynomial σ MinimumGcdNormalizationAux_E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → MinimumGcdNormalizationAux_E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval s))).1 ≠ 0) →
        (q.map (eval fun i => (t i : MinimumGcdNormalizationAux_E)) = minimumTestH.map (eval s) ∨
          q.map (eval fun i => (t i : MinimumGcdNormalizationAux_E)) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r,
          let z := minimumRationalEmbedding
            ((minimumTestCanonicalGcd (algebraMap MinimumGcdNormalizationAux_E MinimumGcdNormalizationAux_TestField) r).eval (algebraMap MinimumGcdNormalizationAux_E MinimumGcdNormalizationAux_TestField ∘ s))
          (P r false).eval (fun i => (t i : ℚ)) = z.re ∧
            (P r true).eval (fun i => (t i : ℚ)) = z.im := by
  classical
  let f := algebraMap MinimumGcdNormalizationAux_E MinimumGcdNormalizationAux_TestField
  choose c hc hcanon using fun r => minimum_test_gcd_scalar (K := MinimumGcdNormalizationAux_TestField) r
  obtain ⟨family,hfamily⟩ := finite_minimum_cover_rational_gcd_family_on_open q hq
  let u (r : Fin 11) := minimumRationalEmbedding (c r)⁻¹
  let normalize (P : Fin 11 → Bool → MvPolynomial σ ℚ) (r : Fin 11) :
      Bool → MvPolynomial σ ℚ
    | false => C (u r).re * P r false - C (u r).im * P r true
    | true => C (u r).re * P r true + C (u r).im * P r false - C (u r).im * P r true
  refine ⟨family.image normalize, fun t s hs ho hh => ?_⟩
  obtain ⟨P,hP,hE⟩ := hfamily t s hs ho hh
  refine ⟨normalize P, Finset.mem_image_of_mem _ hP, fun r => ?_⟩
  let z := minimumRationalEmbedding (eval (f ∘ s) (minimumTestCanonicalGcd f r))
  let raw := minimumRationalEmbedding (f (eval s (minimumSelectedGcd minimumTestH r)))
  have hraw : raw = minimumRationalEmbedding (c r) * z := by
    unfold raw z
    rw [← eval_mapped_point, hcanon r, map_mul, eval_C, map_mul]
  have hz : u r*raw = z := by
    dsimp only [u]
    rw [hraw, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc r), map_one, one_mul]
  have hre := hE r false
  have him := hE r true
  change (P r false).eval (fun i => (t i : ℚ)) = ((eval s (minimumSelectedGcd minimumTestH r)).re : ℚ) at hre
  change (P r true).eval (fun i => (t i : ℚ)) = ((eval s (minimumSelectedGcd minimumTestH r)).im : ℚ) at him
  have hRe : (P r false).eval (fun i => (t i : ℚ)) = raw.re := by
    simpa only [raw, f, minimumRationalEmbedding_integral] using hre
  have hIm : (P r true).eval (fun i => (t i : ℚ)) = raw.im := by
    simpa only [raw, f, minimumRationalEmbedding_integral] using him
  have hzRe : (u r).re*raw.re - (u r).im*raw.im = z.re := by
    simpa only [QuadraticAlgebra.re_mul, neg_one_mul, neg_mul, one_mul, sub_eq_add_neg] using congrArg QuadraticAlgebra.re hz
  have hzIm : (u r).re*raw.im + (u r).im*raw.re - (u r).im*raw.im = z.im := by
    simpa only [QuadraticAlgebra.im_mul, neg_one_mul, neg_mul, one_mul, sub_eq_add_neg] using congrArg QuadraticAlgebra.im hz
  change (normalize P r false).eval (fun i => (t i : ℚ)) = z.re ∧
    (normalize P r true).eval (fun i => (t i : ℚ)) = z.im
  constructor
  · simpa only [normalize, map_sub, map_mul, eval_C, hRe, hIm] using hzRe
  · simpa only [normalize, map_sub, map_add, map_mul, eval_C, hRe, hIm] using hzIm

/-- The rational polynomial map b in the fifteen ordinary coordinates.
The Boolean index selects the coefficient of 1 or ω. -/
noncomputable def minimumTestRationalTable (r : Fin 11) (k : Bool) :
    MvPolynomial TestVariable ℚ :=
  let f := algebraMap MinimumGcdNormalizationAux_E MinimumGcdNormalizationAux_TestField
  let p := minimumTestCanonicalGcd f r
  coordinatePolynomial k (map minimumRationalEmbedding
    (minimumOrdinarySubstitution (f QuadraticAlgebra.omega) p))

theorem minimum_test_rational_table_eval (s : TestVariable → ℤ) (r : Fin 11) (k : Bool) :
    (minimumTestRationalTable r k).eval (fun i => (s i : ℚ)) =
      rationalCoordinate k (minimumRationalEmbedding
        ((minimumTestCanonicalGcd (algebraMap MinimumGcdNormalizationAux_E MinimumGcdNormalizationAux_TestField) r).eval
          (algebraMap MinimumGcdNormalizationAux_E MinimumGcdNormalizationAux_TestField ∘ minimumOrdinaryTestInput s))) := by
  let f := algebraMap MinimumGcdNormalizationAux_E MinimumGcdNormalizationAux_TestField
  let g := minimumRationalEmbedding
  let α := minimumOrdinarySubstitution (f QuadraticAlgebra.omega)
  let x : TestVariable → MinimumGcdNormalizationAux_TestField := fun i => (s i : MinimumGcdNormalizationAux_TestField)
  let p := minimumTestCanonicalGcd f r
  have hx : (fun i => algebraMap ℚ MinimumRationalEisenstein (s i : ℚ)) = g ∘ x := by
    funext i
    simp only [x, Function.comp_apply, map_intCast]
  have hcomp : (eval x).comp α = eval (f ∘ minimumOrdinaryTestInput s) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [α, minimumOrdinarySubstitution]
    · intro i
      have h αi : eval x (map f αi) = f (eval (fun j => (s j : MinimumGcdNormalizationAux_E)) αi) := by
        simpa only [x, Function.comp_def, map_intCast] using
          eval_mapped_point f (fun j => (s j : MinimumGcdNormalizationAux_E)) αi
      have hi := DFunLike.congr_fun (minimumOrdinarySubstitution_map f) (X i)
      change map f (minimumOrdinarySubstitution (QuadraticAlgebra.omega : MinimumGcdNormalizationAux_E) (X i)) =
        α (map f (X i)) at hi
      rw [map_X] at hi
      rw [RingHom.comp_apply, eval_X, ← hi, h]
      rfl
  unfold minimumTestRationalTable
  rw [coordinatePolynomial_eval, hx, eval_mapped_point]
  exact congrArg (fun z => rationalCoordinate k (g z)) (DFunLike.congr_fun hcomp p)

/-- On primitive ordinary test values in the retained open, an
arbitrary covering map recovers the rational table using one of its
finitely many polynomial maps from §5.1. -/
theorem finite_minimum_cover_rational_table_on_open {σ : Type*}
    (q : Quadruple (MvPolynomial σ MinimumGcdNormalizationAux_E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → ℤ),
        (let H := minimumTestHOrdinary.map (eval s);
          ∃ u v w z : ℤ, u*H.x + v*H.y + w*H.z + z*H.w = 1) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval (minimumOrdinaryTestInput s)))).1 ≠ 0) →
        (let H := (minimumTestHOrdinary.map (eval s)).map (Int.castRingHom MinimumGcdNormalizationAux_E);
          q.map (eval fun i => (t i : MinimumGcdNormalizationAux_E)) = H ∨ q.map (eval fun i => (t i : MinimumGcdNormalizationAux_E)) = H.scale (-1)) →
        ∃ P ∈ family, ∀ r k,
          (P r k).eval (fun i => (t i : ℚ)) = (minimumTestRationalTable r k).eval (fun i => (s i : ℚ)) := by
  obtain ⟨family,hf⟩ := finite_minimum_cover_canonical_family_on_open q hq
  refine ⟨family, fun t s hbez ho hh => ?_⟩
  obtain ⟨u,v,w,z,hbez⟩ := hbez
  have hp : MinimumTestPrimitive (minimumTestH.map (eval (minimumOrdinaryTestInput s))) := by
    rw [← minimum_test_ordinary_eval s]
    exact integer_primitive_maps_to_pair_primitive (Int.castRingHom MinimumGcdNormalizationAux_E) hbez
  obtain ⟨P,hP,hvalue⟩ := hf t (minimumOrdinaryTestInput s) hp ho (by
    simpa only [minimum_test_ordinary_eval s] using hh)
  refine ⟨P,hP,fun r k => ?_⟩
  rw [minimum_test_rational_table_eval]
  cases k
  · exact (hvalue r).1
  · exact (hvalue r).2

end FourCubes.Minimum

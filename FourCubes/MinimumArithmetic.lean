module

public import FourCubes.Coverage
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

@[expose] public section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum

theorem pair_sum_product_identity {R : Type*} [CommRing R] (x a b c : R)
    (h : x^3 + a^3 + b^3 + c^3 = 0) :
    3 * (a+b) * (a+c) * (b+c) =
      (x+a+b+c) * ((x+a+b+c)^2 - 3*(x+a+b+c)*x + 3*x^2) := by
  linear_combination -h

/-- The valuations required of a hit with unit global content are incompatible.
The norm parity and the gcd product are hypotheses supplied by the preceding
arithmetic in the paper. -/
theorem unit_content_valuation_contradiction
    (g₂ g₃ g₄ n₂ n₃ n₄ : ℕ)
    (h₂ : g₂ + 2*n₂ = 1) (h₃ : g₃ + 2*n₃ = 1)
    (h₄ : g₄ + 2*n₄ = 1) (hprod : g₂ + g₃ + g₄ = 1) : False := by
  omega


/-- A hit of p times a primitive integer vector has global factor of
absolute value 1 or p. The Bézout identity records primitivity. -/
theorem global_factor_abs_of_prime_hit {n p : ℕ} (hp : p.Prime)
    (D : ℤ) (v x coeff : Fin n → ℤ)
    (hbez : ∑ i, coeff i * x i = 1)
    (hhit : ∀ i, D * v i = (p : ℤ) * x i) :
    D.natAbs = 1 ∨ D.natAbs = p := by
  have hdiv (i : Fin n) : D ∣ coeff i * ((p : ℤ) * x i) := by
    rw [← hhit i]
    exact dvd_mul_of_dvd_right (dvd_mul_right D _) _
  have hsum : D ∣ ∑ i, coeff i * ((p : ℤ) * x i) :=
    Finset.dvd_sum fun i _ => hdiv i
  have heq : (∑ i, coeff i * ((p : ℤ) * x i)) = p := by
    calc
      _ = (p : ℤ) * ∑ i, coeff i * x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = p := by rw [hbez, mul_one]
  rw [heq] at hsum
  exact (Nat.dvd_prime hp).mp (by simpa using Int.natAbs_dvd_natAbs.mpr hsum)


/-- After excluding the unit case by the valuation contradiction, recover
the common sign in the scalar and the primitive residual vector. -/
theorem prime_hit_signed_residual {n p : ℕ} (hp : p.Prime)
    (D : ℤ) (v x coeff : Fin n → ℤ)
    (hbez : ∑ i, coeff i * x i = 1)
    (hhit : ∀ i, D * v i = (p : ℤ) * x i)
    (hunit : D.natAbs ≠ 1) :
    (D = (p : ℤ) ∧ v = x) ∨
      (D = -(p : ℤ) ∧ v = fun i => -x i) := by
  have hD := (global_factor_abs_of_prime_hit hp D v x coeff hbez hhit).resolve_left hunit
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Int.natAbs_eq D with h | h
  · have hd : D = (p : ℤ) := by omega
    refine Or.inl ⟨hd, funext fun i => mul_left_cancel₀ hp0 ?_⟩
    simpa [hd] using hhit i
  · have hd : D = -(p : ℤ) := by omega
    refine Or.inr ⟨hd, funext fun i => mul_left_cancel₀ (neg_ne_zero.mpr hp0) ?_⟩
    simpa [hd] using hhit i


/-- The three linear factors used in the pair-gcd argument. -/
theorem cube_pair_factors {R : Type*} [CommRing R]
    (ω x y : R) (hω : ω^2 + ω + 1 = 0) :
    (x+y)*(x+ω*y)*(x+ω^2*y) = x^3+y^3 := by
  have hc : ω^3 = 1 := by
    linear_combination (ω-1)*hω
  have hq : ω^2 = -ω-1 := by linear_combination hω
  calc
    (x+y)*(x+ω*y)*(x+ω^2*y) =
        (x+y)*(x^2 + (ω + ω^2)*x*y + ω^3*y^2) := by ring
    _ = x^3+y^3 := by rw [hc, hq]; ring

/-- Section 5.1 cancellation after removing a common polynomial factor.
The reduced factors are relatively prime in the polynomial ring. -/
theorem reduced_pair_complement_divisibility {R : Type*}
    [CommRing R] [IsDomain R] [DecompositionMonoid R]
    {g a c aRest cRest : R} (hg : g ≠ 0) (hcoprime : IsRelPrime a c)
    (hidentity : (g*a)*aRest + (g*c)*cRest = 0) :
    c ∣ aRest ∧ a ∣ cRest := by
  have he : a*aRest = -(c*cRest) := by
    apply mul_left_cancel₀ hg
    linear_combination hidentity
  have hneg : c*cRest = -(a*aRest) := by
    linear_combination he
  have hc : c ∣ a*aRest := ⟨-cRest, by rw [he, mul_neg]⟩
  have ha : a ∣ c*cRest := ⟨-aRest, by rw [hneg, mul_neg]⟩
  exact ⟨hcoprime.symm.dvd_of_dvd_mul_left hc, hcoprime.dvd_of_dvd_mul_left ha⟩

/-- At a prime where the three coefficients remain distinct, a selected
factor and the product of the two complementary factors cannot both
vanish unless both coordinates vanish in the residue domain. -/
theorem pair_zero_of_distinct_factor_roots {R : Type*} [CommRing R] [IsDomain R]
    {x y η η' η'' : R} (hne' : η ≠ η') (hne'' : η ≠ η'')
    (hselected : x + η*y = 0) (hother : (x + η'*y)*(x + η''*y) = 0) :
    x = 0 ∧ y = 0 := by
  have recover (θ : R) (hθ : η ≠ θ) (hz : x + θ*y = 0) : x = 0 ∧ y = 0 := by
    have hm : (η-θ)*y = 0 := by linear_combination hselected - hz
    have hy := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hθ)
    exact ⟨by simpa [hy] using hselected, hy⟩
  rcases mul_eq_zero.mp hother with h | h
  · exact recover η' hne' h
  · exact recover η'' hne'' h

/-- If the other two factors each contain exactly one factor λ, their
product cannot be divisible by λ³. -/
theorem ramified_pair_product_not_dvd_cube {R : Type*} [CommRing R] [IsDomain R]
    {lam a b : R} (hlam : Prime lam) (ha : ¬ lam ∣ a) (hb : ¬ lam ∣ b) :
    ¬ lam^3 ∣ (lam*a)*(lam*b) := by
  rintro ⟨q, hq⟩
  have he : a*b = lam*q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hlam.ne_zero)
    calc
      lam^2 * (a*b) = (lam*a)*(lam*b) := by ring
      _ = lam^3*q := hq
      _ = lam^2 * (lam*q) := by ring
  exact (hlam.dvd_mul.mp ⟨q, he⟩).elim ha hb


/-- Changing from the selected factor to the two complementary factors
adds lam times a residue unit. A selected value divisible by lam³
therefore leaves exactly one lam in each complementary factor. -/
theorem ramified_pair_excludes_common_cube {R : Type*} [CommRing R] [IsDomain R]
    {lam selected u v : R} (hprime : Prime lam) (hu : ¬ lam ∣ u) (hv : ¬ lam ∣ v)
    (hselected : lam^3 ∣ selected) :
    ¬ lam^3 ∣ (selected + lam*u)*(selected + lam*v) := by
  obtain ⟨q, rfl⟩ := hselected
  have hdiv : lam ∣ lam^2*q := ⟨lam*q, by ring⟩
  have primeFree (a : R) (ha : ¬ lam ∣ a) : ¬ lam ∣ lam^2*q+a := by
    intro h
    exact ha (by simpa only [add_sub_cancel_left] using dvd_sub h hdiv)
  have eu : lam^3*q + lam*u = lam*(lam^2*q+u) := by ring
  have ev : lam^3*q + lam*v = lam*(lam^2*q+v) := by ring
  rw [eu, ev]
  exact ramified_pair_product_not_dvd_cube hprime (primeFree u hu) (primeFree v hv)


/-- If a common divisor of the reduced pair values maps to zero in a
residue domain where the linear roots remain distinct, every coordinate
of the original quadruple maps to zero. -/
theorem reduced_pair_residue_obstruction {R S : Type*}
    [CommRing R] [CommRing S] [IsDomain S] (reduce : R →+* S)
    {p g a c x y z w η η₁ η₂ θ θ₁ θ₂ : R}
    (hp : reduce p = 0) (ha : p ∣ a) (hc : p ∣ c)
    (hleft : x + η*y = g*a) (hright : z + θ*w = g*c)
    (hleftRest : c ∣ (x+η₁*y)*(x+η₂*y))
    (hrightRest : a ∣ (z+θ₁*w)*(z+θ₂*w))
    (hη₁ : reduce η ≠ reduce η₁) (hη₂ : reduce η ≠ reduce η₂)
    (hθ₁ : reduce θ ≠ reduce θ₁) (hθ₂ : reduce θ ≠ reduce θ₂) :
    reduce x = 0 ∧ reduce y = 0 ∧ reduce z = 0 ∧ reduce w = 0 := by
  have zero_of_dvd {r v : R} (hr : reduce r = 0) (h : r ∣ v) : reduce v = 0 := by
    obtain ⟨q, rfl⟩ := h
    rw [map_mul, hr, zero_mul]
  have hA := zero_of_dvd hp ha
  have hC := zero_of_dvd hp hc
  have leftSelected := congrArg reduce hleft
  have rightSelected := congrArg reduce hright
  simp only [map_add, map_mul, hA, hC, mul_zero] at leftSelected rightSelected
  have leftRest := zero_of_dvd hC hleftRest
  have rightRest := zero_of_dvd hA hrightRest
  simp only [map_add, map_mul] at leftRest rightRest
  obtain ⟨hx, hy⟩ := pair_zero_of_distinct_factor_roots hη₁ hη₂ leftSelected leftRest
  obtain ⟨hz, hw⟩ := pair_zero_of_distinct_factor_roots hθ₁ hθ₂ rightSelected rightRest
  exact ⟨hx, hy, hz, hw⟩

/-- Comparing both polynomial gcd values against the same evaluated gcd
gives a finite set of ratios once both finite correction sets are known. -/
theorem finite_gcd_correction_ratios {K : Type*} [Field K] [DecidableEq K]
    (left right : Finset K) {u v common : K}
    (hu : ∃ a ∈ left, common = a*u)
    (hv : ∃ b ∈ right, b ≠ 0 ∧ common = b*v)
    (hleft : ∀ a ∈ left, a ≠ 0) :
    ∃ q ∈ (left ×ˢ right).image (fun p => p.2 / p.1), u = q*v := by
  obtain ⟨a, ha, hA⟩ := hu
  obtain ⟨b, hb, _, hB⟩ := hv
  refine ⟨b/a, Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
  apply mul_left_cancel₀ (hleft a ha)
  calc
    a*u = b*v := hA.symm.trans hB
    _ = a*((b/a)*v) := by rw [← mul_assoc, mul_comm a (b/a), div_mul_cancel₀ _ (hleft a ha)]

/-- Choose one correction constant per row. Multiplying each polynomial
gcd by its chosen constant produces a single finite polynomial family
that accounts for every simultaneous rowwise hit. -/
theorem finite_row_rescaled_polynomial_family {K σ Row : Type*} [Field K] [Fintype Row]
    (gcdRow : Row → MvPolynomial σ K) (ratios : Row → Finset K) :
    ∃ family : Finset (Row → MvPolynomial σ K),
      ∀ (point : σ → K) (target : Row → K),
        (∀ r, ∃ c ∈ ratios r, target r = c * MvPolynomial.eval point (gcdRow r)) →
        ∃ P ∈ family, ∀ r, MvPolynomial.eval point (P r) = target r := by
  classical
  let mapFor (c : ∀ r, ↥(ratios r)) (r : Row) := MvPolynomial.C (c r : K) * gcdRow r
  refine ⟨Finset.univ.image mapFor, fun point target h => ?_⟩
  choose c hc hvalue using h
  let chosen : ∀ r, ↥(ratios r) := fun r => ⟨c r, hc r⟩
  refine ⟨mapFor chosen, Finset.mem_image.mpr ⟨chosen, Finset.mem_univ _, rfl⟩, fun r => ?_⟩
  simpa [mapFor, chosen] using (hvalue r).symm


/-- Outside characteristic three the three Eisenstein linear coefficients
remain pairwise distinct. -/
theorem eisenstein_roots_distinct {S : Type*} [CommRing S] [IsDomain S] {ω : S}
    (hω : ω^2 + ω + 1 = 0) (hthree : (3 : S) ≠ 0) :
    (1 : S) ≠ ω ∧ (1 : S) ≠ ω^2 ∧ ω ≠ ω^2 := by
  have hone : (1 : S) ≠ ω := by
    intro h
    apply hthree
    rw [← h] at hω
    linear_combination hω
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at hω
  have hc : ω^3 = 1 := by linear_combination (ω-1)*hω
  refine ⟨hone, ?_, ?_⟩
  · intro h
    apply hone
    linear_combination -hc - ω*h
  · intro h
    apply hone
    apply mul_left_cancel₀ hω0
    linear_combination h


/-- If every prime divisor is associated to lam and lam^(n+1) does not
divide the correction, its only possibilities are unit multiples of
lam^k for k ≤ n. -/
theorem bounded_single_prime_correction {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {lam : R} (n : ℕ)
    {d : R} (hbound : ¬ lam^(n+1) ∣ d)
    (hsupport : ∀ q : R, Prime q → q ∣ d → Associated q lam) :
    ∃ k ≤ n, ∃ u : Rˣ, d = lam^k * (u : R) := by
  induction n generalizing d with
  | zero =>
    have hdne : d ≠ 0 := by
      rintro rfl
      exact hbound (dvd_zero _)
    by_cases hu : IsUnit d
    · obtain ⟨u, rfl⟩ := hu
      exact ⟨0, le_rfl, u, by simp⟩
    · obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hdne
      have hd := (hsupport q (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq) hqd).dvd'.trans hqd
      exact False.elim (hbound (by simpa using hd))
  | succ n ih =>
    have hdne : d ≠ 0 := by
      rintro rfl
      exact hbound (dvd_zero _)
    by_cases hu : IsUnit d
    · obtain ⟨u, rfl⟩ := hu
      exact ⟨0, Nat.zero_le _, u, by simp⟩
    · obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hdne
      obtain ⟨r, rfl⟩ := (hsupport q (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq) hqd).dvd'.trans hqd
      have hrbound : ¬ lam^(n+1) ∣ r := by
        rintro ⟨v, rfl⟩
        apply hbound
        refine ⟨v, ?_⟩
        rw [← mul_assoc, ← pow_succ' lam (n+1)]
      obtain ⟨k, hk, u, rfl⟩ := ih hrbound fun q hq hqr =>
        hsupport q hq (hqr.trans (dvd_mul_left r lam))
      exact ⟨k+1, Nat.succ_le_succ hk, u, by rw [pow_succ', mul_assoc]⟩

/-- In particular the exponent in the pair-gcd correction lies in Fin 3. -/
theorem pair_correction_exponent {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {lam d : R}
    (hbound : ¬ lam^3 ∣ d)
    (hsupport : ∀ q : R, Prime q → q ∣ d → Associated q lam) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = lam^k.val * (u : R) := by
  obtain ⟨k, hk, u, h⟩ := bounded_single_prime_correction 2 hbound hsupport
  exact ⟨⟨k, by omega⟩, u, h⟩

/-- The finite list of allowed units and the three exponents give a finite
list of correction factors in any coefficient field. -/
theorem finite_pair_correction_list {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
    (embed : R →+* K) (lam : R) (units : Finset Rˣ) :
    ∃ corrections : Finset K, ∀ k : Fin 3, ∀ u ∈ units,
      embed (lam^k.val * (u : R)) ∈ corrections := by
  refine ⟨(Finset.univ ×ˢ units).image (fun p : Fin 3 × Rˣ => embed (lam^p.1.val * (p.2 : R))), ?_⟩
  intro k u hu
  exact Finset.mem_image.mpr ⟨(k, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩


/-- In the Eisenstein relation, a prime above 3 is associated to 1-ω
as soon as the latter is known to be prime. -/
theorem eisenstein_prime_above_three {R : Type*} [CommRing R] [IsDomain R]
    {ω q : R} (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω)) (hq : Prime q)
    (hd : q ∣ (3 : R)) : Associated q (1-ω) := by
  have he : (1-ω)^2 = 3*(-ω) := by linear_combination hω
  have hsq : q ∣ (1-ω)^2 := he.symm ▸ dvd_mul_of_dvd_left hd _
  rw [pow_two] at hsq
  exact hq.associated_of_dvd hlam ((hq.dvd_mul.mp hsq).elim id id)

/-- Combine exclusion outside characteristic three with the exponent
bound at 1-ω. -/
theorem eisenstein_pair_correction {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ω d : R}
    (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (hbound : ¬ (1-ω)^3 ∣ d)
    (hsupport : ∀ q : R, Prime q → q ∣ d → q ∣ (3 : R)) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = (1-ω)^k.val * (u : R) :=
  pair_correction_exponent hbound fun q hq hd =>
    eisenstein_prime_above_three hω hlam hq (hsupport q hq hd)


/-- At a primitive hit, a prime common divisor of the two reduced pair
values must divide three. -/
theorem primitive_pair_prime_divides_three {R : Type*} [CommRing R] [IsDomain R]
    {ω q g a c x y z w : R} (hω : ω^2 + ω + 1 = 0) (hq : Prime q)
    (ha : q ∣ a) (hc : q ∣ c)
    (hleft : x+y = g*a) (hright : z+w = g*c)
    (hleftRest : c ∣ (x+ω*y)*(x+ω^2*y))
    (hrightRest : a ∣ (z+ω*w)*(z+ω^2*w))
    (hprim : ∀ q : R, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    q ∣ (3 : R) := by
  by_contra hthree
  let I : Ideal R := Ideal.span {q}
  letI : I.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  let reduce := Ideal.Quotient.mk I
  have test (r : R) : reduce r = 0 ↔ q ∣ r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hω' : reduce ω ^ 2 + reduce ω + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg reduce hω
  have hd3 : (3 : R ⧸ I) ≠ 0 := by
    intro h
    exact hthree ((test 3).mp (by
      change Ideal.Quotient.mk I (3 : R) = 0
      simpa only [map_ofNat] using h))
  obtain ⟨h₁, h₂, _⟩ := eisenstein_roots_distinct hω' hd3
  have hw₁ : reduce 1 ≠ reduce ω := by simpa only [map_one] using h₁
  have hw₂ : reduce 1 ≠ reduce (ω^2) := by simpa only [map_one, map_pow] using h₂
  have left : x + 1*y = g*a := by simpa only [one_mul] using hleft
  have right : z + 1*w = g*c := by simpa only [one_mul] using hright
  obtain ⟨hx, hy, hz, hw⟩ := reduced_pair_residue_obstruction reduce
    ((test q).mpr (dvd_refl q)) ha hc left right hleftRest hrightRest hw₁ hw₂ hw₁ hw₂
  exact hq.not_dvd_one (hprim q ((test x).mp hx) ((test y).mp hy)
    ((test z).mp hz) ((test w).mp hw))

/-- The complementary pair product has less than three factors of 1-ω
if its selected sum is divisible by that cube and y is a residue unit. -/
theorem eisenstein_ramified_pair {R : Type*} [CommRing R] [IsDomain R]
    {ω x y : R} (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (hy : ¬ (1-ω) ∣ y) (hselected : (1-ω)^3 ∣ x+y) :
    ¬ (1-ω)^3 ∣ (x+ω*y)*(x+ω^2*y) := by
  have hc : ω^3 = 1 := by linear_combination (ω-1)*hω
  have hpow : ¬ (1-ω) ∣ ω^2 := by
    intro h
    apply hlam.not_dvd_one
    have hcube : (1-ω) ∣ ω^3 := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_left h _
    exact hc ▸ hcube
  have hu : ¬ (1-ω) ∣ -y := by simpa only [dvd_neg] using hy
  have hv : ¬ (1-ω) ∣ ω^2*y := fun h => (hlam.dvd_mul.mp h).elim hpow hy
  have huEq : x+ω*y = (x+y) + (1-ω)*(-y) := by ring
  have hvEq : x+ω^2*y = (x+y) + (1-ω)*(ω^2*y) := by linear_combination y*hc
  rw [huEq, hvEq]
  exact ramified_pair_excludes_common_cube hlam hu hv hselected

/-- The normalized selected factors x+y and z+w at a primitive hit
produce only the three ramified correction exponents. -/
theorem primitive_normalized_pair_correction {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ω g a c d x y z w : R}
    (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (hda : d ∣ a) (hdc : d ∣ c)
    (hleft : x+y = g*a) (hright : z+w = g*c)
    (hleftRest : c ∣ (x+ω*y)*(x+ω^2*y))
    (hrightRest : a ∣ (z+ω*w)*(z+ω^2*w))
    (hprim : ∀ q : R, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = (1-ω)^k.val * (u : R) := by
  apply eisenstein_pair_correction hω hlam
  · intro hd3
    have hA := hd3.trans hda
    have hC := hd3.trans hdc
    have hX : (1-ω)^3 ∣ x+y := hleft ▸ dvd_mul_of_dvd_right hA _
    have hZ : (1-ω)^3 ∣ z+w := hright ▸ dvd_mul_of_dvd_right hC _
    by_cases hy : (1-ω) ∣ y
    · by_cases hw : (1-ω) ∣ w
      · have hpow : (1-ω) ∣ (1-ω)^3 := ⟨(1-ω)^2, by ring⟩
        have hx : (1-ω) ∣ x := by simpa only [add_sub_cancel_right] using dvd_sub (hpow.trans hX) hy
        have hz : (1-ω) ∣ z := by simpa only [add_sub_cancel_right] using dvd_sub (hpow.trans hZ) hw
        exact hlam.not_dvd_one (hprim _ hx hy hz hw)
      · exact eisenstein_ramified_pair hω hlam hw hZ (hA.trans hrightRest)
    · exact eisenstein_ramified_pair hω hlam hy hX (hC.trans hleftRest)
  · intro q hq hqd
    exact primitive_pair_prime_divides_three hω hq (hqd.trans hda) (hqd.trans hdc)
      hleft hright hleftRest hrightRest hprim


/-- The two unselected roots, in cyclic order relative to the selected one. -/
def pairRoot {R : Type*} [Monoid R] (ω : R) (i : Fin 3) : R := ω^i.val

private theorem pairRoot_next {R : Type*} [CommRing R] (ω : R) (hc : ω^3 = 1)
    (i : Fin 3) : pairRoot ω (i+1) = ω * pairRoot ω i := by
  fin_cases i
  · change ω^1 = ω * ω^0
    simp
  · change ω^2 = ω * ω^1
    ring
  · change ω^0 = ω * ω^2
    rw [pow_zero, ← pow_succ' _ 2, hc]

private theorem pairRoot_second {R : Type*} [CommRing R] (ω : R) (hc : ω^3 = 1)
    (i : Fin 3) : pairRoot ω ((i+1)+1) = ω^2 * pairRoot ω i := by
  rw [pairRoot_next ω hc (i+1), pairRoot_next ω hc i, pow_two, mul_assoc]

private theorem dvd_of_dvd_cube_unit_mul {R : Type*} [CommRing R] {u q r : R}
    (hu : u^3 = 1) (h : q ∣ u*r) : q ∣ r := by
  have he : u^2*(u*r) = r := by rw [← mul_assoc, ← pow_succ, hu, one_mul]
  exact he ▸ dvd_mul_of_dvd_right h _

/-- Arbitrary selections of the first factor in each of the two pairs
have the same correction bound, since cycling the roots is a unit
change in the paired coordinate. -/
theorem primitive_pair_correction_cyclic {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {ω g a c d x y z w : R}
    (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (i j : Fin 3) (hda : d ∣ a) (hdc : d ∣ c)
    (hleft : x+pairRoot ω i*y = g*a) (hright : z+pairRoot ω j*w = g*c)
    (hleftRest : c ∣ (x+pairRoot ω (i+1)*y)*(x+pairRoot ω ((i+1)+1)*y))
    (hrightRest : a ∣ (z+pairRoot ω (j+1)*w)*(z+pairRoot ω ((j+1)+1)*w))
    (hprim : ∀ q : R, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ k : Fin 3, ∃ u : Rˣ, d = (1-ω)^k.val * (u : R) := by
  have hc : ω^3 = 1 := by linear_combination (ω-1)*hω
  have hunit (l : Fin 3) : (pairRoot ω l)^3 = 1 := by
    unfold pairRoot
    rw [← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
  apply primitive_normalized_pair_correction hω hlam hda hdc hleft hright
  · simpa only [pairRoot_next ω hc, pairRoot_second ω hc, pow_two, mul_assoc] using hleftRest
  · simpa only [pairRoot_next ω hc, pairRoot_second ω hc, pow_two, mul_assoc] using hrightRest
  · intro q hx hy hz hw
    exact hprim q hx (dvd_of_dvd_cube_unit_mul (hunit i) hy)
      hz (dvd_of_dvd_cube_unit_mul (hunit j) hw)

/-- A Bézout identity over the integers remains a primitivity certificate
after embedding the coordinates in a larger coefficient ring. -/
theorem integer_primitive_maps_to_pair_primitive {R : Type*} [CommRing R]
    (embed : ℤ →+* R) {x y z w u v s t : ℤ}
    (hbez : u*x+v*y+s*z+t*w = 1) :
    ∀ q : R, q ∣ embed x → q ∣ embed y → q ∣ embed z → q ∣ embed w → q ∣ 1 := by
  intro q hx hy hz hw
  have h := congrArg embed hbez
  simp only [map_add, map_mul, map_one] at h
  rw [← h]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
    (dvd_mul_of_dvd_right hz _)) (dvd_mul_of_dvd_right hw _)


/-- Section 5.1 over the concrete Eisenstein integer ring. The exponent
bound uses the verified Euclidean ring and the prime of norm three. -/
theorem integral_eisenstein_pair_correction
    {g a c d x y z w : Eisenstein.IntegerRing}
    (i j : Fin 3) (hda : d ∣ a) (hdc : d ∣ c)
    (hleft : x+pairRoot QuadraticAlgebra.omega i*y = g*a)
    (hright : z+pairRoot QuadraticAlgebra.omega j*w = g*c)
    (hleftRest : c ∣ (x+pairRoot QuadraticAlgebra.omega (i+1)*y)*
      (x+pairRoot QuadraticAlgebra.omega ((i+1)+1)*y))
    (hrightRest : a ∣ (z+pairRoot QuadraticAlgebra.omega (j+1)*w)*
      (z+pairRoot QuadraticAlgebra.omega ((j+1)+1)*w))
    (hprim : ∀ q : Eisenstein.IntegerRing, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ k : Fin 3, ∃ u : Eisenstein.IntegerRingˣ,
      d = (1-QuadraticAlgebra.omega)^k.val * (u : Eisenstein.IntegerRing) := by
  have hω : (QuadraticAlgebra.omega : Eisenstein.IntegerRing)^2 +
      QuadraticAlgebra.omega + 1 = 0 := by decide
  exact primitive_pair_correction_cyclic hω Eisenstein.integerRing_lambda_prime i j hda hdc
    hleft hright hleftRest hrightRest hprim


/-- The concrete list of possible correction factors for Section 5.1. -/
noncomputable def integralEisensteinCorrections : Finset Eisenstein.IntegerRing := by
  classical
  let unitCoeffs : Finset (ℤ × ℤ) :=
    ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] : List (ℤ × ℤ)).toFinset
  exact (Finset.univ ×ˢ unitCoeffs).image fun p : Fin 3 × (ℤ × ℤ) =>
    (1-QuadraticAlgebra.omega)^p.1.val * ⟨p.2.1, p.2.2⟩

theorem integral_eisenstein_correction_mem {d : Eisenstein.IntegerRing}
    (h : ∃ k : Fin 3, ∃ u : Eisenstein.IntegerRingˣ,
      d = (1-QuadraticAlgebra.omega)^k.val * (u : Eisenstein.IntegerRing)) :
    d ∈ integralEisensteinCorrections := by
  classical
  obtain ⟨k, u, rfl⟩ := h
  unfold integralEisensteinCorrections
  refine Finset.mem_image.mpr ⟨(k, ((u : Eisenstein.IntegerRing).re, (u : Eisenstein.IntegerRing).im)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr
      (Eisenstein.integerRing_unit_coefficients u.isUnit)⟩
  · rfl


/-- The numerical gcd used for comparison at an integer point. -/
noncomputable def integralPairGcd (a c : Eisenstein.IntegerRing) : Eisenstein.IntegerRing :=
  EuclideanDomain.gcd a c

/-- Multiplying both arguments by the same scalar multiplies their gcd
up to one unit, including when one of the arguments is zero. -/
theorem integralPairGcd_mul_associated (g a c : Eisenstein.IntegerRing) :
    Associated (g * integralPairGcd a c) (integralPairGcd (g*a) (g*c)) := by
  classical
  letI : GCDMonoid Eisenstein.IntegerRing := EuclideanDomain.gcdMonoid _
  exact (gcd_mul_left' g a c).symm

/-- For a primitive hit, the numerical gcd differs from the evaluated
polynomial common factor by an element of the concrete finite list. -/
theorem integral_pair_gcd_specialization
    {g a c x y z w : Eisenstein.IntegerRing}
    (i j : Fin 3)
    (hleft : x+pairRoot QuadraticAlgebra.omega i*y = g*a)
    (hright : z+pairRoot QuadraticAlgebra.omega j*w = g*c)
    (hleftRest : c ∣ (x+pairRoot QuadraticAlgebra.omega (i+1)*y)*
      (x+pairRoot QuadraticAlgebra.omega ((i+1)+1)*y))
    (hrightRest : a ∣ (z+pairRoot QuadraticAlgebra.omega (j+1)*w)*
      (z+pairRoot QuadraticAlgebra.omega ((j+1)+1)*w))
    (hprim : ∀ q : Eisenstein.IntegerRing, q ∣ x → q ∣ y → q ∣ z → q ∣ w → q ∣ 1) :
    ∃ correction ∈ integralEisensteinCorrections,
      integralPairGcd (x+pairRoot QuadraticAlgebra.omega i*y)
        (z+pairRoot QuadraticAlgebra.omega j*w) = correction * g := by
  obtain ⟨k, u, hu⟩ := integral_eisenstein_pair_correction i j
    (EuclideanDomain.gcd_dvd_left a c) (EuclideanDomain.gcd_dvd_right a c)
    hleft hright hleftRest hrightRest hprim
  obtain ⟨v, hv⟩ := integralPairGcd_mul_associated g a c
  refine ⟨(1-QuadraticAlgebra.omega)^k.val * (↑(u*v) : Eisenstein.IntegerRing),
    integral_eisenstein_correction_mem ⟨k, u*v, rfl⟩, ?_⟩
  rw [hleft, hright, ← hv, integralPairGcd, hu, Units.val_mul]
  ring

/-- If exactly one selected polynomial vanishes identically, its
nonzero partner can be used directly as the common factor. -/
theorem integral_pair_gcd_zero_selection (a : Eisenstein.IntegerRing) :
    Associated (integralPairGcd 0 a) a ∧ Associated (integralPairGcd a 0) a := by
  classical
  letI : GCDMonoid Eisenstein.IntegerRing := EuclideanDomain.gcdMonoid _
  exact ⟨gcd_zero_left' a, gcd_zero_right' a⟩


/-- Rotate the selected root to the first position without changing the
sum-of-cubes factorization. -/
theorem cube_pair_factors_cyclic {R : Type*} [CommRing R] (ω x y : R)
    (hω : ω^2 + ω + 1 = 0) (i : Fin 3) :
    (x+pairRoot ω i*y)*(x+pairRoot ω (i+1)*y)*(x+pairRoot ω ((i+1)+1)*y) = x^3+y^3 := by
  have hc : ω^3 = 1 := by linear_combination (ω-1)*hω
  have hi : (pairRoot ω i)^3 = 1 := by
    unfold pairRoot
    rw [← pow_mul, Nat.mul_comm, pow_mul, hc, one_pow]
  have h := cube_pair_factors ω x (pairRoot ω i*y) hω
  rw [mul_pow, hi, one_mul] at h
  simpa only [pairRoot_next ω hc, pairRoot_second ω hc, pow_two, mul_assoc] using h

noncomputable def polynomialPairGcd {σ : Type*}
    (a c : MvPolynomial σ Eisenstein.IntegerRing) : MvPolynomial σ Eisenstein.IntegerRing := by
  letI : GCDMonoid (MvPolynomial σ Eisenstein.IntegerRing) :=
    UniqueFactorizationMonoid.toGCDMonoid _
  exact gcd a c

/-- Apply the finite specialization correction to a single polynomial
row of a four-cube solution map. Only a pair of identically zero selected
polynomials is excluded. -/
theorem polynomial_pair_gcd_specializes {σ : Type*}
    (X Y Z W : MvPolynomial σ Eisenstein.IntegerRing)
    (hidentity : X^3+Y^3+Z^3+W^3 = 0) (i j : Fin 3)
    (point : σ → Eisenstein.IntegerRing)
    (hprim : ∀ q : Eisenstein.IntegerRing,
      q ∣ X.eval point → q ∣ Y.eval point → q ∣ Z.eval point → q ∣ W.eval point → q ∣ 1)
    (hpair : X + MvPolynomial.C (pairRoot QuadraticAlgebra.omega i)*Y ≠ 0 ∨
      Z + MvPolynomial.C (pairRoot QuadraticAlgebra.omega j)*W ≠ 0) :
    ∃ correction ∈ integralEisensteinCorrections,
      integralPairGcd (X.eval point+pairRoot QuadraticAlgebra.omega i*Y.eval point)
        (Z.eval point+pairRoot QuadraticAlgebra.omega j*W.eval point) =
      correction * (polynomialPairGcd (X+MvPolynomial.C (pairRoot QuadraticAlgebra.omega i)*Y)
        (Z+MvPolynomial.C (pairRoot QuadraticAlgebra.omega j)*W)).eval point := by
  letI : GCDMonoid (MvPolynomial σ Eisenstein.IntegerRing) :=
    UniqueFactorizationMonoid.toGCDMonoid _
  let ω : Eisenstein.IntegerRing := QuadraticAlgebra.omega
  let coeff (k : Fin 3) : MvPolynomial σ Eisenstein.IntegerRing := MvPolynomial.C (pairRoot ω k)
  let A := X + coeff i * Y
  let B := Z + coeff j * W
  let g := polynomialPairGcd A B
  let aRest := (X+coeff (i+1)*Y)*(X+coeff ((i+1)+1)*Y)
  let cRest := (Z+coeff (j+1)*W)*(Z+coeff ((j+1)+1)*W)
  have hω : ω^2 + ω + 1 = 0 := by decide
  have hpω : (MvPolynomial.C ω : MvPolynomial σ Eisenstein.IntegerRing)^2 + MvPolynomial.C ω + 1 = 0 := by
    simpa only [map_pow, map_add, map_one, map_zero] using
      congrArg (MvPolynomial.C : Eisenstein.IntegerRing →+* MvPolynomial σ Eisenstein.IntegerRing) hω
  have hcoeff (k : Fin 3) : coeff k = pairRoot (MvPolynomial.C ω) k := by simp [coeff, pairRoot]
  have heA : A*aRest = X^3+Y^3 := by
    unfold A aRest
    simp only [hcoeff]
    rw [← mul_assoc]
    exact cube_pair_factors_cyclic _ _ _ hpω _
  have heB : B*cRest = Z^3+W^3 := by
    unfold B cRest
    simp only [hcoeff]
    rw [← mul_assoc]
    exact cube_pair_factors_cyclic _ _ _ hpω _
  have hgne : g ≠ 0 := by
    intro h
    have hag : gcd A B = 0 := h
    exact hpair.elim (fun ha => ha ((gcd_eq_zero_iff A B).mp hag).1)
      (fun hb => hb ((gcd_eq_zero_iff A B).mp hag).2)
  obtain ⟨a, c, ha, hc, hcop⟩ := extract_gcd A B
  change A = g*a at ha
  change B = g*c at hc
  have hh : (g*a)*aRest+(g*c)*cRest = 0 := by
    rw [← ha, ← hc, heA, heB, ← add_assoc]
    exact hidentity
  obtain ⟨haRest, hcRest⟩ :=
    reduced_pair_complement_divisibility hgne (gcd_isUnit_iff_isRelPrime.mp hcop) hh
  have hea := congrArg (MvPolynomial.eval point) ha
  have hec := congrArg (MvPolynomial.eval point) hc
  simp only [A, B, coeff, map_add, map_mul, MvPolynomial.eval_C] at hea hec
  have hda := map_dvd (MvPolynomial.eval point) haRest
  have hdc := map_dvd (MvPolynomial.eval point) hcRest
  simp only [aRest, cRest, coeff, map_add, map_mul, MvPolynomial.eval_C] at hda hdc
  exact integral_pair_gcd_specialization i j hea hec hda hdc hprim


theorem integralPairGcd_neg_associated (a c : Eisenstein.IntegerRing) :
    Associated (integralPairGcd a c) (integralPairGcd (-a) (-c)) := by
  apply associated_of_dvd_dvd
  · exact EuclideanDomain.dvd_gcd (dvd_neg.mpr (EuclideanDomain.gcd_dvd_left a c))
      (dvd_neg.mpr (EuclideanDomain.gcd_dvd_right a c))
  · exact EuclideanDomain.dvd_gcd (dvd_neg.mp (EuclideanDomain.gcd_dvd_left (-a) (-c)))
      (dvd_neg.mp (EuclideanDomain.gcd_dvd_right (-a) (-c)))

theorem integral_eisenstein_corrections_mul_unit {d : Eisenstein.IntegerRing}
    (hd : d ∈ integralEisensteinCorrections) (u : Eisenstein.IntegerRingˣ) :
    d * (u : Eisenstein.IntegerRing) ∈ integralEisensteinCorrections := by
  classical
  obtain ⟨⟨k, a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hd
  have hab := (List.mem_toFinset.mp ((Finset.mem_product.mp hp).2))
  have hN : Eisenstein.integerRingNorm (⟨a, b⟩ : Eisenstein.IntegerRing) = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hUnit : IsUnit (⟨a, b⟩ : Eisenstein.IntegerRing) :=
    Unitary.isUnit_coe (U := ⟨_, QuadraticAlgebra.mem_unitary
      (by rwa [← Eisenstein.integerRingNorm_eq_norm])⟩)
  obtain ⟨v, hv⟩ := hUnit
  rw [← hv, mul_assoc, ← Units.val_mul]
  exact integral_eisenstein_correction_mem ⟨k, v*u, rfl⟩

/-- A simultaneous change of sign in the hit can be absorbed into the
same finite correction list. -/
theorem integral_pair_correction_neg_target {a c g d : Eisenstein.IntegerRing}
    (hd : d ∈ integralEisensteinCorrections) (h : integralPairGcd a c = d*g) :
    ∃ e ∈ integralEisensteinCorrections, integralPairGcd (-a) (-c) = e*g := by
  obtain ⟨u, hu⟩ := integralPairGcd_neg_associated a c
  refine ⟨d*(u : Eisenstein.IntegerRing), integral_eisenstein_corrections_mul_unit hd u, ?_⟩
  rw [← hu, h]
  ring

end FourCubes.Minimum

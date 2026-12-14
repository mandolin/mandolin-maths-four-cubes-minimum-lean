module

public import FourCubes.MinimumArithmetic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

namespace FourCubes.Minimum

variable {R : Type*} [CommRing R] [GCDMonoid R]

private theorem emultiplicity_gcd_min (p a b : R) :
    emultiplicity p (gcd a b) = min (emultiplicity p a) (emultiplicity p b) := by
  apply le_antisymm
  · exact le_min (emultiplicity_le_emultiplicity_of_dvd_right (gcd_dvd_left a b))
      (emultiplicity_le_emultiplicity_of_dvd_right (gcd_dvd_right a b))
  · by_cases hab : emultiplicity p a ≤ emultiplicity p b
    · rw [min_eq_left hab]
      exact emultiplicity_le_emultiplicity_iff.mpr fun n h =>
        dvd_gcd h (emultiplicity_le_emultiplicity_iff.mp hab n h)
    · have hba := le_of_not_ge hab
      rw [min_eq_right hba]
      exact emultiplicity_le_emultiplicity_iff.mpr fun n h =>
        dvd_gcd (emultiplicity_le_emultiplicity_iff.mp hba n h) h

private theorem complementary_gcd_emultiplicity (p a b s : R) (h : a+b = s) :
    emultiplicity p (gcd a s) = emultiplicity p (gcd b s) := by
  apply emultiplicity_eq_emultiplicity_iff.mpr
  intro n
  simp only [dvd_gcd_iff]
  constructor
  · rintro ⟨ha,hs⟩
    exact ⟨(show s-a = b by rw [← h]; ring) ▸ dvd_sub hs ha, hs⟩
  · rintro ⟨hb,hs⟩
    exact ⟨(show s-b = a by rw [← h]; ring) ▸ dvd_sub hs hb, hs⟩

variable [IsDomain R]

private theorem complementary_pair_gcd_sum (hthree : IsUnit (3 : R)) (p : R) (hp : Prime p)
    (x a b c s : R) (hs : s = x+a+b+c) (hcube : x^3+a^3+b^3+c^3 = 0)
    (hps : p ∣ s) (hx : ¬ p ∣ x) :
    emultiplicity p (gcd (a+b) s) + emultiplicity p (gcd (a+c) s) +
      emultiplicity p (gcd (b+c) s) = emultiplicity p s := by
  have hproduct : 3*(a+b)*(a+c)*(b+c) = s*(s^2-3*s*x+3*x^2) := by
    rw [hs]
    exact pair_sum_product_identity x a b c hcube
  have h3 : ¬ p ∣ (3 : R) := fun h => hp.not_unit (isUnit_of_dvd_unit h hthree)
  have hnorm : ¬ p ∣ s^2-3*s*x+3*x^2 := by
    intro h
    have hd : p ∣ 3*x^2 := by
      have he : 3*x^2 = (s^2-3*s*x+3*x^2)-(s^2-3*s*x) := by ring
      rw [he]
      exact dvd_sub h (dvd_sub (dvd_pow hps (by decide))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hps 3) x))
    exact hx (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left h3))
  have hsum := congrArg (emultiplicity p) hproduct
  simp only [emultiplicity_mul hp, emultiplicity_eq_zero.mpr h3, emultiplicity_eq_zero.mpr hnorm,
    zero_add, add_zero] at hsum
  have hle₁ : emultiplicity p (a+b) ≤ emultiplicity p s := by rw [← hsum]; exact le_self_add.trans le_self_add
  have hle₂ : emultiplicity p (a+c) ≤ emultiplicity p s := by rw [← hsum]; exact le_add_self.trans le_self_add
  have hle₃ : emultiplicity p (b+c) ≤ emultiplicity p s := by rw [← hsum]; exact le_add_self
  simpa only [emultiplicity_gcd_min, min_eq_left hle₁, min_eq_left hle₂, min_eq_left hle₃] using hsum

/-- The product of the three pair-sum gcds is associated to the total sum
for a four-cube quadruple with no common prime divisor. -/
theorem pair_sum_gcd_product [UniqueFactorizationMonoid R] (hthree : IsUnit (3 : R))
    (x a b c : R) (hcube : x^3+a^3+b^3+c^3 = 0)
    (hprim : ∀ p : R, Prime p → p ∣ x → p ∣ a → p ∣ b → ¬ p ∣ c)
    (hs : x+a+b+c ≠ 0) :
    Associated (gcd (x+a) (x+a+b+c) * gcd (x+b) (x+a+b+c) * gcd (x+c) (x+a+b+c))
      (x+a+b+c) := by
  let s := x+a+b+c
  let g := gcd (x+a) s * gcd (x+b) s * gcd (x+c) s
  change Associated g s
  have hg0 (u : R) : gcd u s ≠ 0 := by
    intro hz
    have h := gcd_dvd_right u s
    rw [hz, zero_dvd_iff] at h
    exact hs h
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero (hg0 _) (hg0 _)) (hg0 _)
  have he (p : R) (hp : Prime p) : emultiplicity p g = emultiplicity p s := by
    simp only [g, emultiplicity_mul hp]
    by_cases hps : p ∣ s
    · have ha := complementary_gcd_emultiplicity p (x+a) (b+c) s (by dsimp [s]; ring)
      have hb := complementary_gcd_emultiplicity p (x+b) (a+c) s (by dsimp [s]; ring)
      have hc := complementary_gcd_emultiplicity p (x+c) (a+b) s (by dsimp [s]; ring)
      by_cases hx : p ∣ x
      · by_cases hpa : p ∣ a
        · by_cases hpb : p ∣ b
          · rw [hc]
            exact complementary_pair_gcd_sum hthree p hp c x a b s (by dsimp [s]; ring)
              (by linear_combination hcube) hps (hprim p hp hx hpa hpb)
          · rw [hb]
            simpa only [add_right_comm, add_comm (emultiplicity p (gcd (a+c) s))] using
              complementary_pair_gcd_sum hthree p hp b x a c s (by dsimp [s]; ring)
                (by linear_combination hcube) hps hpb
        · rw [ha]
          simpa only [add_comm, add_left_comm, add_assoc] using
            complementary_pair_gcd_sum hthree p hp a x b c s (by dsimp [s]; ring)
              (by linear_combination hcube) hps hpa
      · rw [ha, hb, hc]
        simpa only [add_comm, add_left_comm, add_assoc] using
          complementary_pair_gcd_sum hthree p hp x a b c s rfl hcube hps hx
    · simp [emultiplicity_gcd_min, emultiplicity_eq_zero.mpr hps]
  exact associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hg).mpr fun p hp => (he p hp).le)
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hs).mpr fun p hp => (he p hp).ge)

noncomputable def rationalPairSumGcd {σ : Type*} (a s : MvPolynomial σ ℚ) : MvPolynomial σ ℚ :=
  letI : GCDMonoid (MvPolynomial σ ℚ) := UniqueFactorizationMonoid.toGCDMonoid _
  gcd a s

/-- The §5.2 gcd product in a rational polynomial ring, with its nonzero
rational scalar made explicit. -/
theorem rational_pair_sum_gcd_product {σ : Type*} (x a b c : MvPolynomial σ ℚ)
    (hcube : x^3+a^3+b^3+c^3 = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ, Prime p → p ∣ x → p ∣ a → p ∣ b → ¬ p ∣ c)
    (hs : x+a+b+c ≠ 0) :
    let s := x+a+b+c
    ∃ c₀ : ℚ, c₀ ≠ 0 ∧
      rationalPairSumGcd (x+a) s * rationalPairSumGcd (x+b) s *
        rationalPairSumGcd (x+c) s = MvPolynomial.C c₀ * s := by
  letI : GCDMonoid (MvPolynomial σ ℚ) := UniqueFactorizationMonoid.toGCDMonoid _
  have hthree : IsUnit (3 : MvPolynomial σ ℚ) := by
    rw [← map_ofNat MvPolynomial.C]
    exact (show IsUnit (3 : ℚ) from (by norm_num : (3 : ℚ) ≠ 0).isUnit).map MvPolynomial.C
  obtain ⟨u, hu⟩ := (pair_sum_gcd_product hthree x a b c hcube hprim hs).symm
  obtain ⟨c₀, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  refine ⟨c₀, hc.ne_zero, ?_⟩
  rw [he, mul_comm] at hu
  exact hu.symm

/-- After removing a nonzero pair-sum gcd, the two remaining linear
factors in each cube sum give the corresponding Eisenstein norm form. -/
theorem reduced_pair_sum_norm_identity {A : Type*} [CommRing A] [IsDomain A]
    {x y z w g a c : A} (hg : g ≠ 0)
    (hcube : x^3+y^3+z^3+w^3 = 0)
    (hleft : x+y = g*a) (hright : z+w = -(g*c)) :
    a*(x^2-x*y+y^2) = c*(z^2-z*w+w^2) := by
  apply mul_left_cancel₀ hg
  linear_combination hcube - (x^2-x*y+y^2)*hleft - (z^2-z*w+w^2)*hright

/-- In the function field the quotient is the quotient of the two norm
forms, as used before the factorization over the Eisenstein field. -/
theorem reduced_pair_sum_norm_quotient {K : Type*} [Field K]
    {x y z w g a c : K} (hg : g ≠ 0)
    (hcube : x^3+y^3+z^3+w^3 = 0)
    (hleft : x+y = g*a) (hright : z+w = -(g*c))
    (hc : c ≠ 0) (hn : x^2-x*y+y^2 ≠ 0) :
    a/c = (z^2-z*w+w^2)/(x^2-x*y+y^2) := by
  rw [div_eq_div_iff hc hn]
  exact (reduced_pair_sum_norm_identity hg hcube hleft hright).trans (mul_comm _ _)

end FourCubes.Minimum

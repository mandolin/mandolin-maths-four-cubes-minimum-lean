module

public import FourCubes.MinimumInverse
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Arithmetic certificates for the Schur replacement of the prime-selection
step in Section 4. -/
namespace FourCubes.Minimum

/-- The prime divisor of a Schur quotient gives a root of the original
polynomial value and avoids every prime dividing the prescribed modulus. -/
theorem schur_prime_of_quotient {modulus base value quotient : ℤ}
    (hvalue : value = base * quotient)
    (hcong : quotient ≡ 1 [ZMOD modulus])
    (hlarge : quotient.natAbs ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ value ∧ ¬ (p : ℤ) ∣ modulus := by
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hlarge
  have hd : (p : ℤ) ∣ quotient :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpq)
  refine ⟨p, hp, hvalue ▸ dvd_mul_of_dvd_right hd base, ?_⟩
  intro hm
  have hdiff : (p : ℤ) ∣ 1 - quotient :=
    dvd_trans hm (Int.modEq_iff_dvd.mp hcong)
  have hone : (p : ℤ) ∣ 1 := by
    simpa using Int.dvd_add hdiff hd
  exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hone))

/-- On the Schur progression the difference of the two polynomial
values is divisible by the modulus times the base value. -/
theorem schur_quotient_of_dvd_difference {modulus base value : ℤ}
    (h : modulus * base ∣ value - base) :
    ∃ quotient : ℤ, value = base * quotient ∧ quotient ≡ 1 [ZMOD modulus] := by
  obtain ⟨k, hk⟩ := h
  refine ⟨1 + modulus*k, ?_, ?_⟩
  · calc
      value = base + (value - base) := by omega
      _ = base * (1 + modulus*k) := by rw [hk]; ring
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-k, by ring⟩

/-- Evaluated integer certificates express that the denominator vanishes
at a root of the minimal polynomial and two chosen values are units there.
The right-hand constants encode the cleared denominators. -/
theorem pole_witness_of_schur_certificates
    {modulus base value quotient den num target denFactor numInverse targetInverse
      numFactor targetFactor numConstant targetConstant : ℤ}
    (hvalue : value = base * quotient)
    (hcong : quotient ≡ 1 [ZMOD modulus])
    (hlarge : quotient.natAbs ≠ 1)
    (hden : den = value * denFactor)
    (hnum : num * numInverse + value * numFactor = numConstant)
    (htarget : target * targetInverse + value * targetFactor = targetConstant)
    (hn : numConstant ∣ modulus) (ht : targetConstant ∣ modulus) :
    ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ modulus ∧
      (p : ℤ) ∣ den ∧ (¬ (p : ℤ) ∣ num) ∧ (¬ (p : ℤ) ∣ target) := by
  obtain ⟨p, hp, hv, hm⟩ := schur_prime_of_quotient hvalue hcong hlarge
  refine ⟨p, hp, hm, hden ▸ dvd_mul_of_dvd_left hv denFactor, ?_, ?_⟩
  · intro hd
    apply hm (dvd_trans ?_ hn)
    rw [← hnum]
    exact Int.dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hv _)
  · intro hd
    apply hm (dvd_trans ?_ ht)
    rw [← htarget]
    exact Int.dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hv _)

/-- Join the Schur witness to the nonexistence of an integral coordinate. -/
theorem pole_certificate_excludes_integer {p : ℕ} {den num target : ℤ}
    (witness : p.Prime ∧ (p : ℤ) ∣ den ∧
      (¬ (p : ℤ) ∣ num) ∧ (¬ (p : ℤ) ∣ target)) :
    (¬ ∃ t : ℤ, num = den * t) ∧ ¬ (p : ℤ) ∣ target :=
  ⟨no_integral_coordinate_at_pole witness.2.1 witness.2.2.1, witness.2.2.2⟩

end FourCubes.Minimum

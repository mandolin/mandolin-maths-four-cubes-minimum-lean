module

public import FourCubes.MinimumSchurPolynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

@[expose] public section

namespace FourCubes.Minimum

open Polynomial

/-- At an integral algebraic generator, a zero denominator and scaled
inverse witnesses give integral polynomial certificates. Schur then
selects a residue at which the pole excludes an integer inverse. -/
theorem pole_residue_of_integral_generator {K : Type*} [Field K] [CharZero K]
    (alpha : K) (ha : IsIntegral ℤ alpha)
    (den num target numInv targetInv : ℤ[X])
    (m n h : ℤ) (hm : m ≠ 0)
    (hn : n ∣ m) (hh : h ∣ m)
    (hd : aeval alpha den = 0)
    (hu : aeval alpha num * aeval alpha numInv = (n : K))
    (hv : aeval alpha target * aeval alpha targetInv = (h : K)) :
    ∃ s : ℤ, ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ m ∧
      (p : ℤ) ∣ den.eval s ∧
      (¬ (p : ℤ) ∣ num.eval s) ∧ (¬ (p : ℤ) ∣ target.eval s) := by
  letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  let f := minpoly ℤ alpha
  obtain ⟨d, hd'⟩ := minpoly.isIntegrallyClosed_dvd ha hd
  have hun : aeval alpha (num * numInv - C n) = 0 := by
    simp [hu]
  have hvt : aeval alpha (target * targetInv - C h) = 0 := by
    simp [hv]
  obtain ⟨u, hu'⟩ := minpoly.isIntegrallyClosed_dvd ha hun
  obtain ⟨v, hv'⟩ := minpoly.isIntegrallyClosed_dvd ha hvt
  obtain ⟨s, p, hp, hroot, hfresh⟩ :=
    schur_prime_at_polynomial_value f (minpoly.natDegree_pos ha) m hm
  have hde : den.eval s = f.eval s * d.eval s := by
    simpa [f] using congrArg (eval s) hd'
  have hue : num.eval s * numInv.eval s - n = f.eval s * u.eval s := by
    simpa [f] using congrArg (eval s) hu'
  have hve : target.eval s * targetInv.eval s - h = f.eval s * v.eval s := by
    simpa [f] using congrArg (eval s) hv'
  refine ⟨s, p, hp, hfresh, hde ▸ dvd_mul_of_dvd_left hroot _, ?_, ?_⟩
  · intro hnum
    apply hfresh (dvd_trans ?_ hn)
    have he : n = num.eval s * numInv.eval s - f.eval s * u.eval s := by omega
    rw [he]
    exact Int.dvd_sub (dvd_mul_of_dvd_left hnum _) (dvd_mul_of_dvd_left hroot _)
  · intro htarget
    apply hfresh (dvd_trans ?_ hh)
    have he : h = target.eval s * targetInv.eval s - f.eval s * v.eval s := by omega
    rw [he]
    exact Int.dvd_sub (dvd_mul_of_dvd_left htarget _) (dvd_mul_of_dvd_left hroot _)

/-- Clearing the rational coefficients of an inverse representation
produces a scaled inverse over the integers. -/
theorem scaled_inverse_of_rational_representation {K : Type*} [Field K] [CharZero K]
    [Algebra ℚ K] [IsScalarTower ℤ ℚ K]
    (alpha z : K) (rep : ℚ[X]) (hr : z * aeval alpha rep = 1) :
    ∃ (inv : ℤ[X]) (n : ℤ), n ≠ 0 ∧ z * aeval alpha inv = (n : K) := by
  let M := nonZeroDivisors ℤ
  let inv := IsLocalization.integerNormalization M rep
  obtain ⟨n, hn, he⟩ := IsLocalization.integerNormalization_spec M rep
  refine ⟨inv, n, ?_, ?_⟩
  · exact nonZeroDivisors.ne_zero hn
  have hs := congrArg (fun p : ℚ[X] => aeval alpha p) he
  change aeval alpha (inv.map (algebraMap ℤ ℚ)) = aeval alpha (n • rep) at hs
  have hl : aeval alpha (inv.map (algebraMap ℤ ℚ)) = aeval alpha inv := by
    simp only [aeval_def, eval₂_map]
    rw [IsScalarTower.algebraMap_eq ℤ ℚ K]
  have hright : aeval alpha (n • rep) = (n : K) * aeval alpha rep := by
    rw [map_zsmul, zsmul_eq_mul]
  rw [hl, hright] at hs
  rw [hs, ← mul_left_comm, hr, mul_one]

end FourCubes.Minimum

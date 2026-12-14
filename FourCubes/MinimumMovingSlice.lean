module

public import FourCubes.Forward

@[expose] public section

namespace FourCubes.Minimum

/-- H on the curve e₁=1+tω, y₁=t, their conjugates, other eᵢ=1,
other yᵢ=0, Z=(1,-1,t-1). Both e and U vary. -/
def movingTestSlice (t : ℤ) : Quadruple ℤ :=
  ⟨9*t^6-35*t^5+66*t^4-57*t^3+34*t^2-12*t+3,
    3*t^7-18*t^6+56*t^5-114*t^4+123*t^3-82*t^2+30*t-6,
    6*t^6-40*t^5+95*t^4-112*t^3+74*t^2-28*t+5,
    -3*t^7+18*t^6-56*t^5+79*t^4-68*t^3+43*t^2-17*t+4⟩

theorem movingTestSlice_cubic (t : ℤ) :
    let l := 1-t+t^2
    cubic (⟨l+t*(-1+2*t), -l+t*(2-t), l*(t-1)⟩ : Triple ℤ) =
      (movingTestSlice t).scale l := by
  ext <;> simp only [cubic, movingTestSlice, Quadruple.scale] <;> ring

/-- The two indicated coordinate polynomials have a constant Bézout
combination. Taking t divisible by that constant preserves primitivity. -/
theorem movingTestSlice_primitive (s d : ℤ)
    (hx : d ∣ (movingTestSlice (49248*s)).x)
    (hz : d ∣ (movingTestSlice (49248*s)).z) : d ∣ 1 := by
  let t := 49248*s
  have hb : (-127362*t^5+717266*t^4-1202503*t^3+715995*t^2-78281*t-18959) *
      (movingTestSlice t).x +
      (191043*t^5-545224*t^4+729114*t^3-128849*t^2+120327*t+21225) *
      (movingTestSlice t).z = 49248 := by
    simp only [movingTestSlice]
    ring
  have hc : d ∣ (49248 : ℤ) :=
    hb ▸ dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hz _)
  have ht : d ∣ t := dvd_mul_of_dvd_left hc s
  have h3 : d ∣ (3 : ℤ) := by
    have he : (movingTestSlice t).x - t*(9*t^5-35*t^4+66*t^3-57*t^2+34*t-12) = 3 := by
      simp only [movingTestSlice]
      ring
    exact he ▸ dvd_sub hx (dvd_mul_of_dvd_left ht _)
  have h5 : d ∣ (5 : ℤ) := by
    have he : (movingTestSlice t).z - t*(6*t^5-40*t^4+95*t^3-112*t^2+74*t-28) = 5 := by
      simp only [movingTestSlice]
      ring
    exact he ▸ dvd_sub hz (dvd_mul_of_dvd_left ht _)
  have he : (2 : ℤ)*3-5 = 1 := by decide
  exact he ▸ dvd_sub (dvd_mul_of_dvd_right h3 2) h5

end FourCubes.Minimum

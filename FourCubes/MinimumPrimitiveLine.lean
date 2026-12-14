module

public import FourCubes.MinimumSchurPolynomial

@[expose] public section

namespace FourCubes.Minimum

open Polynomial

/-- A Bézout constant confines all common divisors of the values to
its own divisors. Once one point on the line is primitive, its congruence
class modulo the constant stays primitive. -/
theorem primitive_on_bezout_progression (a b c d u v w z : ℤ[X])
    (N r t g : ℤ) (hbezout : u*a + v*b + w*c + z*d = C N)
    (hclass : t ≡ r [ZMOD N])
    (hbase : ∀ k : ℤ, k ∣ a.eval r → k ∣ b.eval r → k ∣ c.eval r →
      k ∣ d.eval r → k ∣ 1)
    (ha : g ∣ a.eval t) (hb : g ∣ b.eval t) (hc : g ∣ c.eval t)
    (hd : g ∣ d.eval t) : g ∣ 1 := by
  have he : u.eval t*a.eval t + v.eval t*b.eval t +
      w.eval t*c.eval t + z.eval t*d.eval t = N := by
    simpa using congrArg (eval t) hbezout
  have hN : g ∣ N := he ▸ dvd_add
    (dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
      (dvd_mul_of_dvd_right hc _)) (dvd_mul_of_dvd_right hd _)
  have hrt : g ∣ r - t := dvd_trans hN (Int.modEq_iff_dvd.mp hclass)
  have transport (f : ℤ[X]) (hf : g ∣ f.eval t) : g ∣ f.eval r := by
    have hdiff := dvd_trans hrt (sub_dvd_eval_sub r t f)
    have hadd := dvd_add hdiff hf
    rwa [sub_add_cancel] at hadd
  exact hbase g (transport a ha) (transport b hb) (transport c hc) (transport d hd)

end FourCubes.Minimum

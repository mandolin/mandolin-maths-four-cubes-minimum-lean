module

public import FourCubes.Forward

@[expose] public section

namespace FourCubes.Minimum

/-- On the test-family slice with all eᵢ = 1 and yᵢ = 0,
and Z = (1, -1, c), the output of H is primitive for every integer c.
The second and fourth coordinates sum to -2, while the first is odd. -/
theorem test_slice_primitive (c d : ℤ)
    (hx : d ∣ (cubic (⟨1, -1, c⟩ : Triple ℤ)).x)
    (hy : d ∣ (cubic (⟨1, -1, c⟩ : Triple ℤ)).y)
    (hw : d ∣ (cubic (⟨1, -1, c⟩ : Triple ℤ)).w) : d ∣ 1 := by
  have hsum : (cubic (⟨1, -1, c⟩ : Triple ℤ)).y +
      (cubic (⟨1, -1, c⟩ : Triple ℤ)).w = -2 := by
    simp only [cubic]
    ring
  have htwo : d ∣ (-2 : ℤ) := hsum ▸ dvd_add hy hw
  have hodd : ∃ k : ℤ, (cubic (⟨1, -1, c⟩ : Triple ℤ)).x = 2*k+1 := by
    rcases Int.emod_two_eq_zero_or_one c with he | ho
    · have hc : c = 2*(c/2) := by omega
      exact ⟨6*(c/2)^2+c/2, by
        simp only [cubic]
        conv_lhs => rw [hc]
        generalize c / 2 = u
        ring⟩
    · have hc : c = 2*(c/2)+1 := by omega
      exact ⟨6*(c/2)^2+7*(c/2)+2, by
        simp only [cubic]
        conv_lhs => rw [hc]
        generalize c / 2 = u
        ring⟩
  obtain ⟨k, hk⟩ := hodd
  have hbez : (cubic (⟨1, -1, c⟩ : Triple ℤ)).x + (-2)*k = 1 := by
    rw [hk]
    ring
  exact hbez ▸ dvd_add hx (dvd_mul_of_dvd_left htwo k)

/-- With one rational conjugate pair e₁=e₂=m and all other eᵢ=1,
L=m² and V has a factor m. After the division defining H, a factor m remains. -/
theorem rational_pair_forces_content (m a b c : ℤ) :
    cubic (⟨m*a, m*b, m*c⟩ : Triple ℤ) =
      (cubic (⟨a, b, c⟩ : Triple ℤ)).scale (m^3) := by
  ext <;> simp only [cubic, Quadruple.scale] <;> ring

end FourCubes.Minimum

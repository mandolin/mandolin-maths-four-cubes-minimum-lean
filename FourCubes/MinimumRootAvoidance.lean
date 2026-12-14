module

public import FourCubes.MinimumHilbertNormalization
public import FourCubes.MinimumCoprimeCertificate

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

/-- The finite root avoidance used by the inverse branch argument.
The progression must have a local witness at each prime. -/
def MinimumPrimitiveRootAvoidance : Prop :=
  ∀ (B : Finset (Polynomial MinimumOrdinaryPolynomial)),
    (∀ Q ∈ B, Irreducible (Q.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)) ∧
      1 < Q.natDegree) →
    ∀ (r : TestVariable → ℤ) (M : ℕ), M ≠ 0 →
      (∀ p : ℕ, p.Prime → ∃ t : TestVariable → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval (fun i => r i + (M : ℤ)*t i)) →
      ∀ E : MinimumOrdinaryPolynomial, E ≠ 0 →
        ∃ s : TestVariable → ℤ, (∀ i, s i ≡ r i [ZMOD (M : ℤ)]) ∧
          minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s) ∧
          E.eval (fun i => (s i : ℚ)) ≠ 0 ∧
          ∀ Q ∈ B, ∀ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z ≠ 0

/-- The quantitative Hilbert interface in v1.1 implies finite root avoidance. -/
theorem minimum_primitive_root_avoidance_of_density (hHilbert : MinimumHilbertRootDensity)
    (hCoprime : MinimumCoprimeValueDensity) : MinimumPrimitiveRootAvoidance := by
  intro B hB r M hM hl E hE
  let u (s : TestVariable → ℤ) (i : TestVariable) := r i + (M : ℤ)*s i
  have hM' : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM
  have hzero := minimum_zero_box_density_finset B (fun Q s =>
    ∃ z : ℚ, (Q.map (eval (fun i => (u s i : ℚ)))).eval z = 0)
    (fun Q hQ => minimum_hilbert_root_density_on_progression hHilbert Q
      (hB Q hQ).1 (hB Q hQ).2 r M hM')
  have hBad := minimum_zero_box_density_union (minimum_polynomial_zero_density_on_progression hE r M hM') hzero
  have hlocal : ∀ p : ℕ, p.Prime → ∃ t : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣
      (affinePolynomialSubstitution r (M : ℤ) (minimumOrdinaryTestCoordinate j)).eval t := by
    simpa only [affinePolynomialSubstitution_eval] using hl
  obtain ⟨s,hs,ha⟩ := minimum_primitive_progression_avoids hCoprime r M hM' hlocal hBad
  exact ⟨u s,fun i => (Int.modEq_iff_add_fac.mpr ⟨s i,rfl⟩).symm,hs,
    fun h => ha (Or.inl h),fun Q hQ z hz => ha (Or.inr ⟨Q,hQ,z,hz⟩)⟩

/-- A fresh prime can supply a whole root-free residue class with a
witness for local primitivity. The auxiliary integral polynomial
records the coordinate whose residue must be nonzero. -/
def MinimumHilbertPrimeAvoidance : Prop :=
  ∀ Q : Polynomial MinimumOrdinaryPolynomial, Q.Monic → Irreducible Q → 1 < Q.natDegree →
    ∀ G : MvPolynomial TestVariable ℤ, G ≠ 0 → ∀ N : ℕ, N ≠ 0 →
      ∃ (p : ℕ) (a : TestVariable → ℤ), p.Prime ∧ ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ G.eval a ∧
        ∀ (s : TestVariable → ℤ), (∀ i, s i ≡ a i [ZMOD (p : ℤ)]) →
          ∀ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z ≠ 0

/-- Fresh prime conditions can replace the Hilbert zero-density count.
The coprime-value theorem is applied on one common progression. -/
theorem minimum_primitive_root_avoidance_of_primes (hHilbert : MinimumHilbertPrimeAvoidance) :
    MinimumPrimitiveRootAvoidance := by
  intro B hB r M hM hl E hE
  let G := minimumOrdinaryTestCoordinate 0
  have hG : G ≠ 0 := by
    intro h
    have hval : G.eval minimumOrdinaryBaseInput = 3 := congrArg Quadruple.x minimum_test_ordinary_base_value
    rw [h,map_zero] at hval
    norm_num at hval
  let Bad (Q : Polynomial MinimumOrdinaryPolynomial) (s : TestVariable → ℤ) :=
    ∃ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z = 0
  have h₀ : ∀ p : ℕ, p.Prime → p ∣ M → ∃ j, ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval r := by
    intro p hp hpM
    obtain ⟨t,j,h⟩ := hl p hp
    refine ⟨j,fun hd => h ?_⟩
    have hpoint (i : TestVariable) : r i + (M : ℤ)*t i ≡ r i [ZMOD (M : ℤ)] :=
      (Int.modEq_iff_add_fac.mpr ⟨t i,rfl⟩).symm
    have he := eval_modEq_of_point_modEq (minimumOrdinaryTestCoordinate j) p (fun i =>
      (hpoint i).of_dvd (Int.natCast_dvd_natCast.mpr hpM))
    exact Int.modEq_zero_iff_dvd.mp (he.trans hd.modEq_zero_int)
  have hfresh (Q : Polynomial MinimumOrdinaryPolynomial) (hQ : Q ∈ B) (N : ℕ) (hN : N ≠ 0) :
      ∃ (p : ℕ) (a : TestVariable → ℤ) (j : Fin 4),
        p.Prime ∧ ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval a ∧
        ∀ (s : TestVariable → ℤ), (∀ i, s i ≡ a i [ZMOD (p : ℤ)]) → ¬ Bad Q s := by
    obtain ⟨hmon,hirr,hdegree,hroot⟩ := normalize_hilbert_polynomial Q (hB Q hQ).1 (hB Q hQ).2
    obtain ⟨p,a,hp,hpn,hpG,ha⟩ := hHilbert Q.integralNormalization hmon hirr
      (hdegree.symm ▸ (hB Q hQ).2) G hG N hN
    refine ⟨p,a,0,hp,hpn,hpG,fun s hs => ?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨w,hw⟩ := hroot _ _ hz
    exact ha s hs w hw
  obtain ⟨N,a,hN,hMN,ha,hl',havoid⟩ := progression_avoids_of_fresh_residues B
    minimumOrdinaryTestCoordinate Bad minimumOrdinaryBaseInput r M hM
    minimum_ordinary_test_no_fixed_prime h₀ hfresh
  have hN' : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hN
  have hloc : ∀ p : ℕ, p.Prime → ∃ t : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣
      (affinePolynomialSubstitution a (N : ℤ) (minimumOrdinaryTestCoordinate j)).eval t := by
    simpa only [affinePolynomialSubstitution_eval] using hl'
  obtain ⟨t,ht,hEt⟩ := minimum_primitive_progression_avoids minimum_coprime_value_density
    a N hN' hloc (minimum_polynomial_zero_density_on_progression hE a N hN')
  let s (i : TestVariable) := a i + (N : ℤ)*t i
  refine ⟨s,fun i => ?_,ht,hEt,fun Q hQ z hz => havoid t Q hQ ⟨z,hz⟩⟩
  have hsa : s i ≡ a i [ZMOD (N : ℤ)] := (Int.modEq_iff_add_fac.mpr ⟨t i,rfl⟩).symm
  exact (hsa.of_dvd (Int.natCast_dvd_natCast.mpr hMN)).trans (ha i)

end FourCubes.Minimum

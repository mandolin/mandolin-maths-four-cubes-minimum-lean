module

public import FourCubes.MinimumPoleProgression
public import FourCubes.MinimumTestFunctionField

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

/-- Integer polynomials obtained from the four coordinates of the test
family. -/
noncomputable def minimumOrdinaryTestCoordinate : Fin 4 → MvPolynomial TestVariable ℤ :=
  ![minimumTestHOrdinary.x, minimumTestHOrdinary.y, minimumTestHOrdinary.z, minimumTestHOrdinary.w]

theorem minimum_ordinary_test_no_fixed_prime (p : ℕ) (hp : p.Prime) :
    ∃ j : Fin 4, ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval minimumOrdinaryBaseInput := by
  have hx : (minimumOrdinaryTestCoordinate 0).eval minimumOrdinaryBaseInput = 3 :=
    congrArg Quadruple.x minimum_test_ordinary_base_value
  have hz : (minimumOrdinaryTestCoordinate 2).eval minimumOrdinaryBaseInput = 5 :=
    congrArg Quadruple.z minimum_test_ordinary_base_value
  by_cases h : (p : ℤ) ∣ 3
  · refine ⟨2, fun hdiv => ?_⟩
    rw [hz] at hdiv
    have h1 : (p : ℤ) ∣ 1 := (show (2 : ℤ)*3-5 = 1 by decide) ▸
      Int.dvd_sub (dvd_mul_of_dvd_right h 2) hdiv
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  · exact ⟨0,hx.symm ▸ h⟩

theorem minimum_ordinary_test_prime_avoids_a_coordinate (p : MvPolynomial TestVariable ℚ)
    (hp : Prime p) : ∃ j : Fin 4,
      ¬ p ∣ map (algebraMap ℤ ℚ) (minimumOrdinaryTestCoordinate j) := by
  by_contra! h
  apply hp.not_unit
  exact minimum_test_ordinary_no_rational_common_factor p (h 0) (h 1) (h 2) (h 3)

/-- Restricting the test family to an ordinary integral affine
progression substitutes rᵢ + M Xᵢ in each coordinate. -/
noncomputable def affinePolynomialSubstitution {σ R : Type*} [CommRing R] (r : σ → R) (M : R) :
    MvPolynomial σ R →+* MvPolynomial σ R :=
  eval₂Hom C (fun i => C (r i) + C M * X i)

theorem affinePolynomialSubstitution_eval {σ R : Type*} [CommRing R] (r s : σ → R) (M : R)
    (P : MvPolynomial σ R) :
    (affinePolynomialSubstitution r M P).eval s = P.eval (fun i => r i + M*s i) := by
  have h : (eval s).comp (affinePolynomialSubstitution r M) = eval (fun i => r i + M*s i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affinePolynomialSubstitution]
    · intro i
      simp [affinePolynomialSubstitution]
  exact DFunLike.congr_fun h P

theorem affinePolynomialSubstitution_map {σ R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (r : σ → R) (M : R) (P : MvPolynomial σ R) :
    map f (affinePolynomialSubstitution r M P) = affinePolynomialSubstitution (f ∘ r) (f M) (map f P) := by
  have h : (map f).comp (affinePolynomialSubstitution r M) =
      (affinePolynomialSubstitution (f ∘ r) (f M)).comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affinePolynomialSubstitution]
    · intro i
      simp [affinePolynomialSubstitution]
  exact DFunLike.congr_fun h P

/-- Scaling and translating all parameter variables is invertible over a
field when the scale is nonzero. -/
noncomputable def affinePolynomialEquiv {σ K : Type*} [Field K] (r : σ → K) (M : K)
    (hM : M ≠ 0) : MvPolynomial σ K ≃+* MvPolynomial σ K := by
  let forward := affinePolynomialSubstitution r M
  let inverse : MvPolynomial σ K →+* MvPolynomial σ K :=
    eval₂Hom C (fun i => C M⁻¹ * (X i - C (r i)))
  have hfC (c : K) : forward (C c) = C c := eval₂Hom_C _ _ _
  have hiC (c : K) : inverse (C c) = C c := eval₂Hom_C _ _ _
  have hfX (i : σ) : forward (X i) = C (r i) + C M * X i := eval₂Hom_X' _ _ _
  have hiX (i : σ) : inverse (X i) = C M⁻¹ * (X i - C (r i)) := eval₂Hom_X' _ _ _
  have hmul : C M * C M⁻¹ = (1 : MvPolynomial σ K) := by rw [← map_mul, mul_inv_cancel₀ hM, map_one]
  have hfi : forward.comp inverse = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, hiC, hfC, RingHom.id_apply]
    · intro i
      rw [RingHom.comp_apply, hiX, map_mul, map_sub, hfC, hfC, hfX, add_sub_cancel_left,
        ← mul_assoc, mul_comm (C M⁻¹) (C M), hmul, one_mul, RingHom.id_apply]
  have hif : inverse.comp forward = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, hfC, hiC, RingHom.id_apply]
    · intro i
      rw [RingHom.comp_apply, hfX, map_add, map_mul, hiC, hiC, hiX, ← mul_assoc,
        hmul, one_mul, add_sub_cancel, RingHom.id_apply]
  exact ⟨⟨forward,inverse,DFunLike.congr_fun hif,DFunLike.congr_fun hfi⟩,forward.map_mul,forward.map_add⟩

theorem minimum_ordinary_progression_no_common_factor (r : TestVariable → ℤ) (M : ℤ)
    (hM : M ≠ 0) (p : MvPolynomial TestVariable ℚ)
    (hp : ∀ j, p ∣ map (algebraMap ℤ ℚ)
      (affinePolynomialSubstitution r M (minimumOrdinaryTestCoordinate j))) : IsUnit p := by
  let σ := affinePolynomialEquiv (fun i => (r i : ℚ)) (M : ℚ) (Int.cast_ne_zero.mpr hM)
  have hd (j : Fin 4) : σ.symm p ∣ map (algebraMap ℤ ℚ) (minimumOrdinaryTestCoordinate j) := by
    have hp₀ := hp j
    rw [affinePolynomialSubstitution_map] at hp₀
    change p ∣ σ (map (algebraMap ℤ ℚ) (minimumOrdinaryTestCoordinate j)) at hp₀
    have h₀ : σ.symm p ∣ σ.symm (σ (map (algebraMap ℤ ℚ) (minimumOrdinaryTestCoordinate j))) :=
      map_dvd σ.symm.toRingHom hp₀
    rwa [RingEquiv.symm_apply_apply] at h₀
  have hu := minimum_test_ordinary_no_rational_common_factor (σ.symm p) (hd 0) (hd 1) (hd 2) (hd 3)
  have h : IsUnit (σ (σ.symm p)) := hu.map σ.toRingHom
  rwa [RingEquiv.apply_symm_apply] at h

/-- Specialize the pole progression to the actual test family. This
gives both polynomial and local primitivity hypotheses on that progression. -/
theorem minimum_test_pole_progression {ι : Type*} (branches : Finset ι)
    (inverse : ι → FractionRing (MvPolynomial TestVariable ℚ))
    (N : ℕ) (hN : N ≠ 0)
    (hpole : ∀ b ∈ branches, inverse b ∉ Set.range
      (algebraMap (MvPolynomial TestVariable ℚ) (FractionRing (MvPolynomial TestVariable ℚ)))) :
    ∃ (num den : ι → MvPolynomial TestVariable ℤ) (M : ℕ) (r : TestVariable → ℤ),
      M ≠ 0 ∧ N ∣ M ∧ (∀ i, r i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      (∀ b ∈ branches, den b ≠ 0 ∧
        algebraMap _ _ (map (algebraMap ℤ ℚ) (num b)) /
          algebraMap _ _ (map (algebraMap ℤ ℚ) (den b)) = inverse b) ∧
      (∀ p : MvPolynomial TestVariable ℚ,
        (∀ j, p ∣ map (algebraMap ℤ ℚ)
          (affinePolynomialSubstitution r (M : ℤ) (minimumOrdinaryTestCoordinate j))) →
        IsUnit p) ∧
      (∀ p : ℕ, p.Prime → ∃ t : TestVariable → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (affinePolynomialSubstitution r (M : ℤ) (minimumOrdinaryTestCoordinate j)).eval t) ∧
      ∀ (t : TestVariable → ℤ) b, b ∈ branches →
        ¬ ∃ u : ℤ, (num b).eval (fun i => r i + (M : ℤ)*t i) =
          (den b).eval (fun i => r i + (M : ℤ)*t i)*u := by
  obtain ⟨num,den,M,r,hM,hNM,hr,hfrac,hlocal,hexclude⟩ :=
    pole_progression_of_nonpolynomial_branches branches minimumOrdinaryTestCoordinate
      inverse minimumOrdinaryBaseInput N hN minimum_ordinary_test_no_fixed_prime
      minimum_ordinary_test_prime_avoids_a_coordinate hpole
  refine ⟨num,den,M,r,hM,hNM,hr,hfrac,minimum_ordinary_progression_no_common_factor r M
    (Int.natCast_ne_zero.mpr hM),?_,hexclude⟩
  simpa only [affinePolynomialSubstitution_eval] using hlocal

end FourCubes.Minimum

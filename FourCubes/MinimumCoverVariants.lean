module

public import FourCubes.MinimumIntegerCover

@[expose] public section


namespace FourCubes.Minimum

open MvPolynomial

/-- Reorder the coordinates by a permutation of their four indices. -/
def minimumPermuteQuadruple {R : Type*} (π : Equiv.Perm (Fin 4)) (q : Quadruple R) : Quadruple R :=
  let x : Fin 4 → R := ![q.x,q.y,q.z,q.w]
  ⟨x (π 0),x (π 1),x (π 2),x (π 3)⟩

theorem minimum_permute_quadruple_map {R S : Type*} (f : R → S)
    (π : Equiv.Perm (Fin 4)) (q : Quadruple R) :
    (minimumPermuteQuadruple π q).map f = minimumPermuteQuadruple π (q.map f) := by
  have h (i : Fin 4) : f ((![q.x,q.y,q.z,q.w] : Fin 4 → R) i) =
      (![f q.x,f q.y,f q.z,f q.w] : Fin 4 → S) i := by
    fin_cases i <;> rfl
  apply Quadruple.ext <;> exact h _

theorem minimum_permute_quadruple_cubeSum {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin 4)) (q : Quadruple R) :
    (minimumPermuteQuadruple π q).cubeSum = q.cubeSum := by
  let x : Fin 4 → R := ![q.x,q.y,q.z,q.w]
  have hs := Equiv.sum_comp π (fun i => (x i)^3)
  simpa [x, minimumPermuteQuadruple, Quadruple.cubeSum, Fin.sum_univ_four, add_assoc] using hs

theorem minimum_prime_primitive_iff_content_one (q : Quadruple ℤ) :
    minimumPrimePrimitive ![q.x,q.y,q.z,q.w] ↔ q.content = 1 := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,hab⟩ := minimum_prime_primitive_bezout q h
    obtain ⟨hx,hy,hz,hw⟩ := Quadruple.dvd_content_iff.mp (dvd_refl q.content)
    have hdiv := Int.dvd_add (Int.dvd_add (Int.dvd_add (dvd_mul_of_dvd_right hx a)
      (dvd_mul_of_dvd_right hy b)) (dvd_mul_of_dvd_right hz c)) (dvd_mul_of_dvd_right hw d)
    exact Int.dvd_antisymm q.content_nonneg (by decide) (hab ▸ hdiv) (one_dvd _)
  · intro h p hp
    by_contra! hdiv
    have hd : (p : ℤ) ∣ q.content := Quadruple.dvd_content_iff.mpr ⟨hdiv 0,hdiv 1,hdiv 2,hdiv 3⟩
    rw [h] at hd
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ ((1 : ℕ) : ℤ) from hd))


/-- Over the rationals, a cubic identity on all integer inputs is a
polynomial identity. This matches the pointwise cover condition in v1.1. -/
theorem minimum_rational_cubeSum_identity {σ : Type*}
    (f : Quadruple (MvPolynomial σ ℚ))
    (hf : ∀ t : σ → ℤ, (f.map (eval fun i => (t i : ℚ))).cubeSum = 0) :
    f.cubeSum = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℚ))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro s hs
  simp only [Set.mem_pi,Set.mem_univ,true_implies,Set.mem_range] at hs
  choose t ht using hs
  rw [← show (fun i => (t i : ℚ)) = s from funext ht,map_zero,← Quadruple.cubeSum_map]
  exact hf t

private theorem minimum_integer_cubeSum_identity {σ : Type*}
    (f : Quadruple (MvPolynomial σ ℤ))
    (hf : ∀ t : σ → ℤ, (f.map (eval t)).cubeSum = 0) :
    f.cubeSum = 0 := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
  rw [map_zero,← Quadruple.cubeSum_map]
  apply minimum_rational_cubeSum_identity
  intro t
  rw [minimum_eval_cast_quadruple,Quadruple.cubeSum_map,hf,map_zero]

/-- The primitive lower bound also holds for covers up to permutation. -/
theorem minimum_primitive_permuted_integer_cover_parameters_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval t)).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 → q.content = 1 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval t)) = q) :
    ∃ b : ι, 10 ≤ n b := by
  obtain ⟨b,hb⟩ := minimum_primitive_integer_cover_parameters_of_root_avoidance hRoots
    (fun b : ι × Equiv.Perm (Fin 4) => n b.1) (fun b => minimumPermuteQuadruple b.2 (f b.1))
    (fun b => (minimum_permute_quadruple_cubeSum _ _).trans (minimum_integer_cubeSum_identity (f b.1) (hf b.1))) (by
      intro q hq hprim
      obtain ⟨b,t,π,hh⟩ := hcover q hq ((minimum_prime_primitive_iff_content_one q).mp hprim)
      exact ⟨(b,π),t,Or.inl ((minimum_permute_quadruple_map _ _ _).trans hh)⟩)
  exact ⟨b.1,hb⟩

theorem minimum_primitive_permuted_integer_cover_parameters
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval t)).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 → q.content = 1 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval t)) = q) :
    ∃ b : ι, 10 ≤ n b :=
  minimum_primitive_permuted_integer_cover_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime) n f hf hcover

/-- The all-integer lower bound also holds for covers up to permutation. -/
theorem minimum_all_permuted_integer_cover_parameters_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval t)).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval t)) = q) :
    ∃ b : ι, 11 ≤ n b := by
  obtain ⟨b,hb⟩ := minimum_all_integer_cover_parameters_of_root_avoidance hRoots
    (fun b : ι × Equiv.Perm (Fin 4) => n b.1) (fun b => minimumPermuteQuadruple b.2 (f b.1))
    (fun b => (minimum_permute_quadruple_cubeSum _ _).trans (minimum_integer_cubeSum_identity (f b.1) (hf b.1))) (by
      intro q hq
      obtain ⟨b,t,π,hh⟩ := hcover q hq
      exact ⟨(b,π),t,(minimum_permute_quadruple_map _ _ _).trans hh⟩)
  exact ⟨b.1,hb⟩

theorem minimum_all_permuted_integer_cover_parameters
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval t)).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval t)) = q) :
    ∃ b : ι, 11 ≤ n b :=
  minimum_all_permuted_integer_cover_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime) n f hf hcover

end FourCubes.Minimum

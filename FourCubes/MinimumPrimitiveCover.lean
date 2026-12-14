module

public import FourCubes.MinimumBranchCounting
public import FourCubes.MinimumGcdNormalization

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

abbrev MinimumPrimitiveCoverAux_E := Eisenstein.IntegerRing

noncomputable def MinimumPrimitiveCoverAux_minimumFirstRowReal (i : Fin 11) : MvPolynomial TestVariable ℤ :=
  let r := minimumGcdRow i
  minimumOrdinaryTestCoordinate r.leftFirst +
    C (pairRoot (QuadraticAlgebra.omega : MinimumPrimitiveCoverAux_E) r.leftRoot).re * minimumOrdinaryTestCoordinate r.leftSecond

private theorem minimum_first_row_real_eval (s : TestVariable → ℤ) (i : Fin 11) :
    (MinimumPrimitiveCoverAux_minimumFirstRowReal i).eval s =
      ((minimumSelectPair (QuadraticAlgebra.omega : MinimumPrimitiveCoverAux_E) (minimumGcdRow i)
        (minimumTestH.map (eval (minimumOrdinaryTestInput s)))).1).re := by
  rw [← minimum_test_ordinary_eval]
  let r := minimumGcdRow i
  have h (j : Fin 4) : (![(((minimumTestHOrdinary.map (eval s)).map (Int.castRingHom MinimumPrimitiveCoverAux_E)).x),
      (((minimumTestHOrdinary.map (eval s)).map (Int.castRingHom MinimumPrimitiveCoverAux_E)).y),
      (((minimumTestHOrdinary.map (eval s)).map (Int.castRingHom MinimumPrimitiveCoverAux_E)).z),
      (((minimumTestHOrdinary.map (eval s)).map (Int.castRingHom MinimumPrimitiveCoverAux_E)).w)] : Fin 4 → MinimumPrimitiveCoverAux_E) j =
      ((minimumOrdinaryTestCoordinate j).eval s : MinimumPrimitiveCoverAux_E) := by
    fin_cases j <;> rfl
  dsimp only [MinimumPrimitiveCoverAux_minimumFirstRowReal,minimumSelectPair]
  rw [h,h,map_add,map_mul,eval_C]
  simp

/-- A single nonzero polynomial gives an open set on which the first
selected pair sum in each row is nonzero. -/
theorem minimum_table_principal_open :
    ∃ D : MinimumOrdinaryPolynomial, D ≠ 0 ∧
      ∀ s : TestVariable → ℤ, D.eval (fun j => (s j : ℚ)) ≠ 0 →
        ∀ i : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow i)
            (minimumTestH.map (eval (minimumOrdinaryTestInput s)))).1 ≠ 0 := by
  let D₀ : MvPolynomial TestVariable ℤ := ∏ i : Fin 11, MinimumPrimitiveCoverAux_minimumFirstRowReal i
  let α := Int.castRingHom ℚ
  have he (i : Fin 11) : (MinimumPrimitiveCoverAux_minimumFirstRowReal i).eval minimumOrdinaryBaseInput ≠ 0 := by
    rw [minimum_first_row_real_eval, ← minimum_test_ordinary_eval, minimum_test_ordinary_base_value]
    revert i
    decide
  have hd₀ : D₀ ≠ 0 := by
    intro h
    have hval : D₀.eval minimumOrdinaryBaseInput ≠ 0 := by
      rw [show D₀ = _ from rfl,map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => he i)
    exact hval (by rw [h,map_zero])
  have hα := MvPolynomial.map_injective (σ := TestVariable) α (Int.cast_injective (α := ℚ))
  refine ⟨map α D₀,(map_ne_zero_iff (map α) hα).mpr hd₀,fun s hs i hi => ?_⟩
  have hzero : (MinimumPrimitiveCoverAux_minimumFirstRowReal i).eval s = 0 := by
    rw [minimum_first_row_real_eval,hi,QuadraticAlgebra.re_zero]
  have hz : D₀.eval s = 0 := by
    rw [show D₀ = _ from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  apply hs
  rw [eval_map]
  change eval₂ α (α ∘ s) D₀ = 0
  rw [← eval₂_comp, hz, map_zero]

theorem minimum_eval_cast_quadruple {σ R : Type*} [CommRing R] (f : Quadruple (MvPolynomial σ ℤ))
    (t : σ → ℤ) :
    (f.map (map (Int.castRingHom R))).map (eval fun i => (t i : R)) =
      (f.map (eval t)).map (Int.castRingHom R) := by
  have h (G : MvPolynomial σ ℤ) : (map (Int.castRingHom R) G).eval (fun i => (t i : R)) =
      (Int.castRingHom R) (G.eval t) := by
    rw [eval_map]
    exact (eval₂_comp (Int.castRingHom R) t G).symm
  apply Quadruple.ext <;> exact h _


/-- The finite table family applied directly to integer polynomial maps. -/
theorem finite_minimum_integer_cover_rational_table_on_open {σ : Type*}
    (f : Quadruple (MvPolynomial σ ℤ)) (hf : f.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → ℤ),
        (let H := minimumTestHOrdinary.map (eval s); minimumPrimePrimitive ![H.x,H.y,H.z,H.w]) →
        (∀ i : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow i)
          (minimumTestH.map (eval (minimumOrdinaryTestInput s)))).1 ≠ 0) →
        (let H := minimumTestHOrdinary.map (eval s);
          f.map (eval t) = H ∨ f.map (eval t) = H.scale (-1)) →
        ∃ P ∈ family, ∀ r k,
          (P r k).eval (fun i => (t i : ℚ)) = (minimumTestRationalTable r k).eval (fun i => (s i : ℚ)) := by
  let g := f.map (map (Int.castRingHom MinimumPrimitiveCoverAux_E))
  have hg : g.cubeSum = 0 := by
    dsimp only [g]
    rw [Quadruple.cubeSum_map,hf,map_zero]
  obtain ⟨family,hfamily⟩ := finite_minimum_cover_rational_table_on_open g hg
  refine ⟨family,fun t s hs hopen hh => hfamily t s (minimum_prime_primitive_bezout _ hs) hopen ?_⟩
  rw [show g.map (eval fun i => (t i : MinimumPrimitiveCoverAux_E)) =
      (f.map (eval t)).map (Int.castRingHom MinimumPrimitiveCoverAux_E) from minimum_eval_cast_quadruple _ _]
  rcases hh with h | h
  · exact Or.inl (congrArg (fun x => x.map (Int.castRingHom MinimumPrimitiveCoverAux_E)) h)
  · exact Or.inr (by
      rw [h]
      apply Quadruple.ext <;> simp [Quadruple.map,Quadruple.scale])

theorem minimum_ordinary_test_primitive (s : TestVariable → ℤ)
    (h : minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s)) :
    let H := minimumTestHOrdinary.map (eval s)
    minimumPrimePrimitive ![H.x,H.y,H.z,H.w] := by
  let H := minimumTestHOrdinary.map (eval s)
  have he : (![H.x,H.y,H.z,H.w] : Fin 4 → ℤ) =
      fun j => (minimumOrdinaryTestCoordinate j).eval s := by
    funext j
    fin_cases j <;> rfl
  change minimumPrimePrimitive ![H.x,H.y,H.z,H.w]
  rwa [he]

/-- A finite polynomial cover of the primitive integer solutions has a
map with at least ten parameters, given the two upstream density theorems. -/
theorem minimum_primitive_integer_cover_parameters_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ b, (f b).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      minimumPrimePrimitive ![q.x,q.y,q.z,q.w] →
      ∃ (b : ι) (t : Fin (n b) → ℤ), (f b).map (eval t) = q ∨
        (f b).map (eval t) = q.scale (-1)) :
    ∃ b : ι, 10 ≤ n b := by
  classical
  by_contra! hn
  choose family hfamily using fun b => finite_minimum_integer_cover_rational_table_on_open (f b) (hf b)
  letI := Fintype.ofFinite ι
  let I := Σ b : ι, ↥(family b)
  let a (j : I) (i : Fin 11 × Bool) := j.2.val i.1 i.2
  obtain ⟨D,hD,hopen⟩ := minimum_table_principal_open
  obtain ⟨s,_,hs,hd,hno⟩ := minimum_primitive_input_avoids_table_maps_of_root_avoidance hRoots
    (fun j : I => n j.1) a (fun _ => ⊥) (fun j => Or.inl (Nat.le_of_lt_succ (hn j.1)))
    1 (by decide) D hD
  let q := minimumTestHOrdinary.map (eval s)
  have hq : q.cubeSum = 0 := by
    dsimp only [q]
    rw [Quadruple.cubeSum_map,minimum_test_ordinary_cubeSum,map_zero]
  have hprim : minimumPrimePrimitive ![q.x,q.y,q.z,q.w] := minimum_ordinary_test_primitive s hs
  obtain ⟨b,t,ht⟩ := hcover q hq hprim
  obtain ⟨G,hG,hvalue⟩ := hfamily b t s hprim (hopen s hd) ht
  exact hno ⟨b,⟨G,hG⟩⟩ t bot_le (fun i => hvalue i.1 i.2)

theorem minimum_primitive_integer_cover_parameters
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ b, (f b).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      minimumPrimePrimitive ![q.x,q.y,q.z,q.w] →
      ∃ (b : ι) (t : Fin (n b) → ℤ), (f b).map (eval t) = q ∨
        (f b).map (eval t) = q.scale (-1)) :
    ∃ b : ι, 10 ≤ n b :=
  minimum_primitive_integer_cover_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime) n f hf hcover

end FourCubes.Minimum

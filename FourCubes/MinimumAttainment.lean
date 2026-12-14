module

public import FourCubes.MinimumIntegerValuedCover

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

def MinimumAttainmentAux_cyclicOrder {R : Type*} (q : Quadruple R) (i : Fin 3) : Quadruple R :=
  (![q,q.rotate,q.rotate.rotate] : Fin 3 → Quadruple R) i

private theorem cyclic_order_cubeSum {R : Type*} [CommRing R] (q : Quadruple R) (i : Fin 3) :
    (MinimumAttainmentAux_cyclicOrder q i).cubeSum = q.cubeSum := by
  fin_cases i <;> simp [MinimumAttainmentAux_cyclicOrder,Quadruple.cubeSum_rotate]

private theorem cyclic_order_map {R S : Type*} (f : R → S) (q : Quadruple R) (i : Fin 3) :
    (MinimumAttainmentAux_cyclicOrder q i).map f = MinimumAttainmentAux_cyclicOrder (q.map f) i := by
  fin_cases i <;> rfl

private theorem exists_cyclic_order {R : Type*} {q x : Quadruple R}
    (h : q = x ∨ q.rotate = x ∨ q.rotate.rotate = x) : ∃ i, MinimumAttainmentAux_cyclicOrder q i = x := by
  rcases h with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

/-- A finite family of integer polynomial maps with at most `bound`
parameters per map, covering the indicated integer solutions. -/
def HasIntegerPolynomialCoverWithin (target : Quadruple ℤ → Prop) (bound : ℕ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (f : (b : Fin m) → Quadruple (MvPolynomial (Fin (n b)) ℤ)),
    (∀ b, n b ≤ bound) ∧
    (∀ b (t : Fin (n b) → ℤ), ((f b).map (eval t)).cubeSum = 0) ∧
    ∀ q : Quadruple ℤ, q.cubeSum = 0 → target q →
      ∃ (b : Fin m) (t : Fin (n b) → ℤ), (f b).map (eval t) = q

/-- The ten-parameter companion formula, in three fixed orders, covers the primitive points. -/
theorem primitive_ten_parameter_cover :
    HasIntegerPolynomialCoverWithin (fun q => q.content = 1) 10 := by
  refine ⟨3,fun _ => 10,fun b => MinimumAttainmentAux_cyclicOrder unitFormulaPolynomials b,fun _ => le_rfl,?_,?_⟩
  · intro b t
    rw [Quadruple.cubeSum_map,cyclic_order_cubeSum,unitFormulaPolynomials_identity,map_zero]
  · intro q hq hprim
    obtain ⟨p,hk,h⟩ := ordered_primitive_solution_preimage q hq hprim
    obtain ⟨i,hi⟩ := exists_cyclic_order h
    refine ⟨i,fun j => p.values j.castSucc,?_⟩
    rw [cyclic_order_map,unitFormulaPolynomials_eval,show {p with k := 1} = p from by cases p; simp_all]
    exact hi

/-- The eleven-parameter companion formula, in three fixed orders, covers all integer points. -/
theorem all_integer_eleven_parameter_cover :
    HasIntegerPolynomialCoverWithin (fun _ => True) 11 := by
  refine ⟨3,fun _ => 11,fun b => MinimumAttainmentAux_cyclicOrder formulaPolynomials b,fun _ => le_rfl,?_,?_⟩
  · intro b t
    rw [Quadruple.cubeSum_map,cyclic_order_cubeSum,formulaPolynomials_identity,map_zero]
  · intro q hq _
    obtain ⟨p,h⟩ := ordered_solution_preimage q hq
    obtain ⟨i,hi⟩ := exists_cyclic_order h
    refine ⟨i,p.values,?_⟩
    rwa [cyclic_order_map,formulaPolynomials_eval]

/-- Subject to the two stated upstream results, ten is the minimum number
of integer parameters needed to cover all primitive solutions. -/
theorem primitive_minimum_parameter_count_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance) :
    IsLeast {n | HasIntegerPolynomialCoverWithin (fun q => q.content = 1) n} 10 := by
  refine ⟨primitive_ten_parameter_cover,?_⟩
  rintro bound ⟨m,n,f,hn,hf,hcover⟩
  obtain ⟨b,hb⟩ := minimum_primitive_permuted_integer_cover_parameters_of_root_avoidance hRoots n f hf (by
    intro q hq hprim
    obtain ⟨b,t,ht⟩ := hcover q hq hprim
    exact ⟨b,t,Equiv.refl _, by rw [ht]; cases q; rfl⟩)
  exact hb.trans (hn b)

theorem primitive_minimum_parameter_count
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity) :
    IsLeast {n | HasIntegerPolynomialCoverWithin (fun q => q.content = 1) n} 10 :=
  primitive_minimum_parameter_count_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime)

/-- Subject to the two stated upstream results, eleven is the minimum number
of integer parameters needed to cover all integer solutions. -/
theorem all_integer_minimum_parameter_count_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance) :
    IsLeast {n | HasIntegerPolynomialCoverWithin (fun _ => True) n} 11 := by
  refine ⟨all_integer_eleven_parameter_cover,?_⟩
  rintro bound ⟨m,n,f,hn,hf,hcover⟩
  obtain ⟨b,hb⟩ := minimum_all_permuted_integer_cover_parameters_of_root_avoidance hRoots n f hf (by
    intro q hq
    obtain ⟨b,t,ht⟩ := hcover q hq trivial
    exact ⟨b,t,Equiv.refl _, by rw [ht]; cases q; rfl⟩)
  exact hb.trans (hn b)

theorem all_integer_minimum_parameter_count
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity) :
    IsLeast {n | HasIntegerPolynomialCoverWithin (fun _ => True) n} 11 :=
  all_integer_minimum_parameter_count_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime)

/-- A finite cover up to output permutation by rational polynomials taking
integer values at every integer input, with a bound on each map's arity. -/
def HasIntegerValuedPolynomialCoverWithin (target : Quadruple ℤ → Prop) (bound : ℕ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (f : (b : Fin m) → Quadruple (MvPolynomial (Fin (n b)) ℚ)),
    (∀ b, n b ≤ bound) ∧
    (∀ b (t : Fin (n b) → ℤ), ((f b).map (eval fun i => (t i : ℚ))).cubeSum = 0) ∧
    (∀ b (t : Fin (n b) → ℤ), ∃ v : Quadruple ℤ,
      (f b).map (eval fun i => (t i : ℚ)) = v.map (Int.castRingHom ℚ)) ∧
    ∀ q : Quadruple ℤ, q.cubeSum = 0 → target q →
      ∃ (b : Fin m) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval fun i => (t i : ℚ))) =
          q.map (Int.castRingHom ℚ)

theorem HasIntegerPolynomialCoverWithin.toIntegerValued
    {target : Quadruple ℤ → Prop} {bound : ℕ}
    (h : HasIntegerPolynomialCoverWithin target bound) :
    HasIntegerValuedPolynomialCoverWithin target bound := by
  obtain ⟨m,n,f,hn,hf,hcover⟩ := h
  refine ⟨m,n,fun b => (f b).map (map (Int.castRingHom ℚ)),hn,?_,?_,?_⟩
  · intro b t
    rw [minimum_eval_cast_quadruple,Quadruple.cubeSum_map,hf,map_zero]
  · intro b t
    exact ⟨(f b).map (eval t), minimum_eval_cast_quadruple _ _⟩
  · intro q hq htarget
    obtain ⟨b,t,ht⟩ := hcover q hq htarget
    refine ⟨b,t,Equiv.refl _,?_⟩
    rw [minimum_eval_cast_quadruple,ht]
    cases q
    rfl

/-- The primitive minimum remains ten for the integer-valued rational
polynomial covers of v1.1, including arbitrary output permutation. -/
theorem primitive_integer_valued_minimum_parameter_count_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance) :
    IsLeast {n | HasIntegerValuedPolynomialCoverWithin (fun q => q.content = 1) n} 10 := by
  refine ⟨primitive_ten_parameter_cover.toIntegerValued,?_⟩
  rintro bound ⟨m,n,f,hn,hf,hvalues,hcover⟩
  obtain ⟨b,hb⟩ := minimum_primitive_integer_valued_cover_parameters_of_root_avoidance hRoots
    n f hf hvalues hcover
  exact hb.trans (hn b)

theorem primitive_integer_valued_minimum_parameter_count
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity) :
    IsLeast {n | HasIntegerValuedPolynomialCoverWithin (fun q => q.content = 1) n} 10 :=
  primitive_integer_valued_minimum_parameter_count_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime)

/-- The all-integer minimum remains eleven for the integer-valued rational
polynomial covers of v1.1, including arbitrary output permutation. -/
theorem all_integer_valued_minimum_parameter_count_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance) :
    IsLeast {n | HasIntegerValuedPolynomialCoverWithin (fun _ => True) n} 11 := by
  refine ⟨all_integer_eleven_parameter_cover.toIntegerValued,?_⟩
  rintro bound ⟨m,n,f,hn,hf,hvalues,hcover⟩
  obtain ⟨b,hb⟩ := minimum_all_integer_valued_cover_parameters_of_root_avoidance hRoots
    n f hf hvalues (fun q hq => hcover q hq trivial)
  exact hb.trans (hn b)

theorem all_integer_valued_minimum_parameter_count
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity) :
    IsLeast {n | HasIntegerValuedPolynomialCoverWithin (fun _ => True) n} 11 :=
  all_integer_valued_minimum_parameter_count_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime)

end FourCubes.Minimum

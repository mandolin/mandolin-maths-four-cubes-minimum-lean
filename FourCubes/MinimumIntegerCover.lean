module

public import FourCubes.MinimumContent
public import FourCubes.MinimumPrimitiveCover

@[expose] public section


namespace FourCubes.Minimum

open MvPolynomial

/-- The retained ordinary base class makes the seven selected sums prime
to any prime above the size bound in §5.2. -/
theorem minimum_ordinary_inert_base_sums (p : ℕ) (hp : 19 < p) (s : TestVariable → ℤ)
    (hs : ∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (p : ℤ)]) :
    let q := minimumTestHOrdinary.map (eval s)
    (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j) ∧
    (∀ j, minimumRightPairSum q j ≠ 0) ∧
    ¬ (p : ℤ) ∣ minimumTotalSum q := by
  let h := minimumTestHOrdinary
  let q := h.map (eval s)
  let q₀ : Quadruple ℤ := ⟨3,-6,5,4⟩
  have hdiv (P : MvPolynomial TestVariable ℤ) (hP : (P.eval minimumOrdinaryBaseInput).natAbs ≤ 19)
      (hP₀ : P.eval minimumOrdinaryBaseInput ≠ 0) : ¬ (p : ℤ) ∣ P.eval s := by
    intro hd
    have hbase := (eval_modEq_of_point_modEq P p hs).dvd_iff.mp hd
    exact (hP.trans_lt hp).not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hbase hP₀)
  have hbase : h.map (eval minimumOrdinaryBaseInput) = q₀ := minimum_test_ordinary_base_value
  change (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j) ∧
    (∀ j, minimumRightPairSum q j ≠ 0) ∧ ¬ (p : ℤ) ∣ minimumTotalSum q
  refine ⟨fun j => ?_,fun j => ?_,?_⟩
  · have h₀ := minimumLeftPairSum_map (eval minimumOrdinaryBaseInput) h j
    rw [hbase] at h₀
    rw [show q = _ from rfl,minimumLeftPairSum_map]
    exact hdiv _ (by rw [← h₀]; fin_cases j <;> decide) (by rw [← h₀]; fin_cases j <;> decide)
  · have h₀ := minimumRightPairSum_map (eval minimumOrdinaryBaseInput) h j
    rw [hbase] at h₀
    rw [show q = _ from rfl,minimumRightPairSum_map]
    have hv := hdiv (minimumRightPairSum h j)
      (by rw [← h₀]; fin_cases j <;> decide) (by rw [← h₀]; fin_cases j <;> decide)
    exact fun hz => hv (hz ▸ dvd_zero _)
  · have h₀ := minimumTotalSum_map (eval minimumOrdinaryBaseInput) h
    rw [hbase] at h₀
    rw [show q = _ from rfl,minimumTotalSum_map]
    exact hdiv _ (by rw [← h₀]; decide) (by rw [← h₀]; decide)

def MinimumIntegerCoverAux_minimumSignedPrime (p : ℕ) : Bool → ℤ
  | false => p
  | true => -(p : ℤ)

/-- A finite polynomial cover of all integer solutions has a map with at
least eleven parameters, given the two upstream density theorems. -/
theorem minimum_all_integer_cover_parameters_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ b, (f b).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      ∃ (b : ι) (t : Fin (n b) → ℤ), (f b).map (eval t) = q) :
    ∃ b : ι, 11 ≤ n b := by
  classical
  by_contra! hn
  letI := Fintype.ofFinite ι
  choose D v hfac hcube hprimitive using fun b => minimum_integer_polynomial_content (f b) (hf b)
  choose bound hbound using fun b => minimum_residual_inert_bound (v b) (hcube b) (hprimitive b)
  let shapeBound (b : ι) := max (bound b) ((D b).coeff 0).natAbs
  obtain ⟨p,hp,hp3,hpbound⟩ := exists_inert_prime_gt (max 19 (Finset.univ.sup shapeBound))
  have hp19 : 19 < p := (le_max_left _ _).trans_lt hpbound
  have hpShape (b : ι) : shapeBound b < p :=
    ((Finset.le_sup (s := Finset.univ) (f := shapeBound) (Finset.mem_univ b)).trans
      (le_max_right _ _)).trans_lt hpbound
  choose family hfamily using fun b => finite_minimum_integer_cover_rational_table_on_open (v b) (hcube b)
  let K := { b : ι // ∀ c : ℤ, D b ≠ C c }
  let I := Σ b : K, ↥(family b.val) × Bool
  let a (j : I) (i : Fin 11 × Bool) := j.2.1.val i.1 i.2
  let Q (j : I) := map (algebraMap ℤ ℚ) (D j.1.val) - C (MinimumIntegerCoverAux_minimumSignedPrime p j.2.2 : ℚ)
  let J (j : I) := Ideal.span {Q j}
  have hQ (j : I) : Q j ≠ 0 := by
    intro h
    apply j.1.property (MinimumIntegerCoverAux_minimumSignedPrime p j.2.2)
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
    rw [map_C]
    exact sub_eq_zero.mp h
  obtain ⟨E,hE,hopen⟩ := minimum_table_principal_open
  obtain ⟨s,hres,hs,he,hno⟩ := minimum_primitive_input_avoids_table_maps_of_root_avoidance hRoots
    (fun j : I => n j.1.val) a J
    (fun j => Or.inr ⟨Nat.le_of_lt_succ (hn j.1.val),Q j,Ideal.subset_span (Set.mem_singleton _),hQ j⟩)
    p hp.ne_zero E hE
  let q := minimumTestHOrdinary.map (eval s)
  have hq : q.cubeSum = 0 := by
    dsimp only [q]
    rw [Quadruple.cubeSum_map,minimum_test_ordinary_cubeSum,map_zero]
  have hprim : minimumPrimePrimitive ![q.x,q.y,q.z,q.w] := minimum_ordinary_test_primitive s hs
  have hscaled : (q.scale (p : ℤ)).cubeSum = 0 := by rw [Quadruple.cubeSum_scale,hq,mul_zero]
  obtain ⟨b,t,ht⟩ := hcover _ hscaled
  obtain ⟨hL,hR,hS⟩ := minimum_ordinary_inert_base_sums p hp19 s hres
  obtain ⟨hc,hval⟩ := minimum_inert_content_hit (f b) (v b) (D b) (hfac b) hp
    ((le_max_right _ _).trans_lt (hpShape b)) t q
    (hbound b p hp hp3 ((le_max_left _ _).trans_lt (hpShape b)) t)
    hL hR hS (minimum_prime_primitive_bezout q hprim) ht
  obtain ⟨G,hG,hvalue⟩ := hfamily b t s hprim (hopen s he) (hval.imp And.right And.right)
  obtain ⟨k,hk⟩ : ∃ k, (D b).eval t = MinimumIntegerCoverAux_minimumSignedPrime p k := by
    rcases hval with hp | hp
    · exact ⟨false,hp.1⟩
    · exact ⟨true,hp.1⟩
  let j : I := ⟨⟨b,hc⟩,⟨G,hG⟩,k⟩
  have hJ : J j ≤ RingHom.ker (eval fun i => (t i : ℚ)) := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply RingHom.mem_ker.mpr
    change (eval fun i => (t i : ℚ)) (map (algebraMap ℤ ℚ) (D b) - C (MinimumIntegerCoverAux_minimumSignedPrime p k : ℚ)) = 0
    rw [map_sub,eval_C,eval_map]
    change eval₂ (algebraMap ℤ ℚ) ((algebraMap ℤ ℚ) ∘ t) (D b) - _ = 0
    rw [← eval₂_comp,hk]
    exact sub_self _
  exact hno j t hJ (fun i => hvalue i.1 i.2)

theorem minimum_all_integer_cover_parameters
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ b, (f b).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      ∃ (b : ι) (t : Fin (n b) → ℤ), (f b).map (eval t) = q) :
    ∃ b : ι, 11 ≤ n b :=
  minimum_all_integer_cover_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime) n f hf hcover

end FourCubes.Minimum

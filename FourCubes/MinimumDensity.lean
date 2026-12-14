module

public import FourCubes.MinimumBranchDenominator
public import FourCubes.MinimumTestProgression
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section


namespace FourCubes.Minimum

attribute [local instance 2000] OreLocalization.instAlgebra

open MvPolynomial

/-- The centered integer box of radius `N` in the ordinary test variables. -/
noncomputable def minimumIntegerBox (N : ℕ) : Finset (TestVariable → ℤ) := by
  classical
  exact Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem minimum_integer_box_card (N : ℕ) : (minimumIntegerBox N).card = (2*N+1)^15 := by
  classical
  have h : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [minimumIntegerBox, h, Fintype.card_sum]

noncomputable def minimumBoxCount (S : (TestVariable → ℤ) → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((minimumIntegerBox N).filter S).card

/-- A vanishing proportion in the centered integer boxes. -/
def MinimumZeroBoxDensity (S : (TestVariable → ℤ) → Prop) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (minimumBoxCount S N : ℚ) ≤ ε * (minimumIntegerBox N).card

/-- A positive lower proportion in the centered integer boxes. -/
def MinimumPositiveBoxDensity (S : (TestVariable → ℤ) → Prop) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    δ * (minimumIntegerBox N).card ≤ (minimumBoxCount S N : ℚ)

theorem minimum_zero_box_density_mono {S T : (TestVariable → ℤ) → Prop}
    (hT : MinimumZeroBoxDensity T) (hST : ∀ s, S s → T s) :
    MinimumZeroBoxDensity S := by
  classical
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := hT ε hε
  refine ⟨N₀,fun N hN => le_trans ?_ (hN₀ N hN)⟩
  exact_mod_cast Finset.card_le_card
    (show (minimumIntegerBox N).filter S ⊆ (minimumIntegerBox N).filter T from
      fun s hs => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,hST s (Finset.mem_filter.mp hs).2⟩)

theorem minimum_zero_box_density_union {S T : (TestVariable → ℤ) → Prop}
    (hS : MinimumZeroBoxDensity S) (hT : MinimumZeroBoxDensity T) :
    MinimumZeroBoxDensity (fun s => S s ∨ T s) := by
  classical
  intro ε hε
  obtain ⟨N₁,h₁⟩ := hS (ε/2) (by positivity)
  obtain ⟨N₂,h₂⟩ := hT (ε/2) (by positivity)
  refine ⟨max N₁ N₂,fun N hN => ?_⟩
  have hcount : minimumBoxCount (fun s => S s ∨ T s) N ≤
      minimumBoxCount S N + minimumBoxCount T N := by
    unfold minimumBoxCount
    have hsub : @Finset.filter _ (fun s => S s ∨ T s) (Classical.decPred _) (minimumIntegerBox N) ⊆
        (minimumIntegerBox N).filter S ∪ (minimumIntegerBox N).filter T := by
      intro s hs
      simp only [Finset.mem_filter,Finset.mem_union] at hs ⊢
      exact hs.2.elim (fun h => Or.inl ⟨hs.1,h⟩) (fun h => Or.inr ⟨hs.1,h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc
    _ ≤ (minimumBoxCount S N : ℚ) + (minimumBoxCount T N : ℚ) := by exact_mod_cast hcount
    _ ≤ ε * ((minimumIntegerBox N).card : ℚ) := by
      linarith [h₁ N ((le_max_left _ _).trans hN),h₂ N ((le_max_right _ _).trans hN)]

theorem minimum_zero_box_density_finset {ι : Type*} (B : Finset ι)
    (S : ι → (TestVariable → ℤ) → Prop) (hS : ∀ b ∈ B, MinimumZeroBoxDensity (S b)) :
    MinimumZeroBoxDensity (fun s => ∃ b ∈ B, S b s) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
      intro ε hε
      refine ⟨0,fun N _ => ?_⟩
      simpa [minimumBoxCount] using
        (show 0 ≤ ε * ((minimumIntegerBox N).card : ℚ) by positivity)
  | @insert b B hb ih =>
      have h := minimum_zero_box_density_union (hS b (Finset.mem_insert_self _ _))
        (ih fun c hc => hS c (Finset.mem_insert_of_mem hc))
      simpa only [Finset.mem_insert, exists_eq_or_imp] using h

theorem minimum_positive_box_density_avoids {S T : (TestVariable → ℤ) → Prop}
    (hS : MinimumPositiveBoxDensity S) (hT : MinimumZeroBoxDensity T) :
    ∃ s, S s ∧ ¬T s := by
  classical
  by_contra! h
  obtain ⟨δ,hδ,N₁,h₁⟩ := hS
  obtain ⟨N₂,h₂⟩ := (minimum_zero_box_density_mono hT h) (δ/2) (by positivity)
  let N := max N₁ N₂
  have hcard : (0 : ℚ) < (minimumIntegerBox N).card := by
    rw [minimum_integer_box_card]
    positivity
  have hlt : (δ/2) * ((minimumIntegerBox N).card : ℚ) < δ * (minimumIntegerBox N).card :=
    mul_lt_mul_of_pos_right (by linarith) hcard
  exact hlt.not_ge ((h₁ N (le_max_left _ _)).trans (h₂ N (le_max_right _ _)))

/-- A nonzero polynomial cuts out a set of zero box density, by the
Mathlib Schwartz–Zippel bound. -/
theorem minimum_polynomial_zero_box_density {D : MinimumOrdinaryPolynomial} (hD : D ≠ 0) :
    MinimumZeroBoxDensity (fun s => D.eval (fun i => (s i : ℚ)) = 0) := by
  classical
  let e : TestVariable ≃ Fin (Fintype.card TestVariable) := Fintype.equivFin _
  let P := rename e D
  have hP : P ≠ 0 := fun h => hD ((rename_injective e e.injective) (h.trans (map_zero _).symm))
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ((P.totalDegree : ℚ) / ε)
  refine ⟨N₀,fun N hN => ?_⟩
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let J := I.map ⟨(Int.cast : ℤ → ℚ), Int.cast_injective⟩
  have hJ : J.card = 2*N+1 := by
    rw [Finset.card_map]
    change (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = _
    rw [Int.card_Icc]
    omega
  have hcount : minimumBoxCount (fun s => D.eval (fun i => (s i : ℚ)) = 0) N ≤
      ((Fintype.piFinset fun _ : Fin (Fintype.card TestVariable) => J).filter
        (fun x => P.eval x = 0)).card := by
    unfold minimumBoxCount
    apply Finset.card_le_card_of_injOn (fun s j => (s (e.symm j) : ℚ))
    · intro s hs
      simp only [Finset.mem_coe,Finset.mem_filter] at hs
      obtain ⟨hbox,hzero⟩ := hs
      rw [Finset.mem_coe]
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,?_⟩
      · exact Finset.mem_map.mpr ⟨s (e.symm j), Fintype.mem_piFinset.mp hbox _, rfl⟩
      · simpa [P,eval_rename,Function.comp_def] using hzero
    · intro s _ t _ hst
      funext i
      have h := congrFun hst (e i)
      exact Int.cast_injective (α := ℚ) (by simpa using h)
  have hbound := schwartz_zippel_totalDegree hP J
  have hcard : (0 : ℚ) < (J.card : ℚ)^Fintype.card TestVariable := by rw [hJ]; positivity
  have hJpos : (0 : ℚ) < J.card := by rw [hJ]; positivity
  have hboundQ : (((Fintype.piFinset fun _ : Fin (Fintype.card TestVariable) => J).filter
        (fun x => P.eval x = 0)).card : ℚ) / (J.card : ℚ)^Fintype.card TestVariable ≤
      (P.totalDegree : ℚ) / J.card := by exact_mod_cast hbound
  have hsize : (P.totalDegree : ℚ) / J.card ≤ ε := by
    rw [div_le_iff₀ hJpos, mul_comm, ← div_le_iff₀ hε, hJ]
    exact hN₀.le.trans (by exact_mod_cast (show N₀ ≤ 2*N+1 by omega))
  have hbox : (J.card : ℚ)^Fintype.card TestVariable = (minimumIntegerBox N).card := by
    rw [minimum_integer_box_card,hJ]
    norm_num [Fintype.card_sum]
  calc
    _ ≤ (((Fintype.piFinset fun _ : Fin (Fintype.card TestVariable) => J).filter
        (fun x => P.eval x = 0)).card : ℚ) := by exact_mod_cast hcount
    _ ≤ ε * (minimumIntegerBox N).card := by
      rw [← hbox]
      exact (div_le_iff₀ hcard).mp (hboundQ.trans hsize)

/-- The required centered-box consequence of quantitative Hilbert irreducibility
over the rationals. -/
def MinimumHilbertRootDensity : Prop :=
  ∀ Q : Polynomial MinimumOrdinaryPolynomial,
    Irreducible (Q.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)) →
    1 < Q.natDegree →
    MinimumZeroBoxDensity (fun s =>
      ∃ z : ℚ, (Q.map (eval (fun j => (s j : ℚ)))).eval z = 0)

/-- An integer value is primitive when every rational prime misses a coordinate. -/
def minimumPrimePrimitive (v : Fin 4 → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ v j

/-- The needed positive lower density consequence of the coprime-value theorem
for integral polynomial tuples with no common rational factor or fixed prime. -/
def MinimumCoprimeValueDensity : Prop :=
  ∀ H : Fin 4 → MvPolynomial TestVariable ℤ,
    (∀ j, H j ≠ 0) →
    (∀ p : MinimumOrdinaryPolynomial,
      (∀ j, p ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit p) →
    (∀ p : ℕ, p.Prime → ∃ s : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s) →
    MinimumPositiveBoxDensity (fun s => minimumPrimePrimitive (fun j => (H j).eval s))


/-- Affine substitution in the parameter variables preserves the two
hypotheses on the polynomial in the Hilbert count. -/
theorem minimum_hilbert_root_density_on_progression (hHilbert : MinimumHilbertRootDensity)
    (Q : Polynomial MinimumOrdinaryPolynomial)
    (hQ : Irreducible (Q.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)))
    (hdeg : 1 < Q.natDegree) (r : TestVariable → ℤ) (M : ℤ) (hM : M ≠ 0) :
    MinimumZeroBoxDensity (fun s =>
      ∃ z : ℚ, (Q.map (eval (fun j => ((r j + M*s j : ℤ) : ℚ)))).eval z = 0) := by
  let A := MinimumOrdinaryPolynomial
  let F := MinimumOrdinaryFunctionField
  let f := algebraMap A F
  let e := affinePolynomialEquiv (fun j => (r j : ℚ)) (M : ℚ) (Int.cast_ne_zero.mpr hM)
  let E : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv e
  have hcomm : f.comp e.toRingHom = E.toRingHom.comp f := by
    apply RingHom.ext
    intro p
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap e p).symm
  have hQ' : Irreducible ((Q.map e.toRingHom).map f) := by
    rw [Polynomial.map_map,hcomm,← Polynomial.map_map]
    exact (show Irreducible (Polynomial.mapEquiv E (Q.map f)) from hQ.map (Polynomial.mapEquiv E))
  have hdeg' : 1 < (Q.map e.toRingHom).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective (f := e.toRingHom) e.injective]
  apply minimum_zero_box_density_mono (hHilbert _ hQ' hdeg')
  intro s
  have hmap : (eval (fun j => (s j : ℚ))).comp e.toRingHom =
      eval (fun j => ((r j + M*s j : ℤ) : ℚ)) := by
    apply RingHom.ext
    intro p
    change (affinePolynomialSubstitution (fun j => (r j : ℚ)) (M : ℚ) p).eval
      (fun j => (s j : ℚ)) = _
    simpa only [Int.cast_add, Int.cast_mul] using
      affinePolynomialSubstitution_eval (fun j => (r j : ℚ)) (fun j => (s j : ℚ)) (M : ℚ) p
  intro hroot
  simpa only [Polynomial.map_map,hmap] using hroot

theorem minimum_polynomial_zero_density_on_progression {D : MinimumOrdinaryPolynomial}
    (hD : D ≠ 0) (r : TestVariable → ℤ) (M : ℤ) (hM : M ≠ 0) :
    MinimumZeroBoxDensity (fun s => D.eval (fun j => ((r j + M*s j : ℤ) : ℚ)) = 0) := by
  let e := affinePolynomialEquiv (fun j => (r j : ℚ)) (M : ℚ) (Int.cast_ne_zero.mpr hM)
  have he : e D ≠ 0 := (map_ne_zero_iff e e.injective).mpr hD
  apply minimum_zero_box_density_mono (minimum_polynomial_zero_box_density he)
  intro s hs
  change (affinePolynomialSubstitution (fun j => (r j : ℚ)) (M : ℚ) D).eval
    (fun j => (s j : ℚ)) = 0
  simpa only [Int.cast_add,Int.cast_mul,affinePolynomialSubstitution_eval] using hs

/-- Testing whether an integer point in a source component hits the ordinary
rational table. -/
def minimumComponentHit {n : ℕ} (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) (s : TestVariable → ℤ) : Prop :=
  ∃ t : Fin n → ℤ, P ≤ RingHom.ker (eval (fun i => (t i : ℚ))) ∧
    ∀ i : Fin 11 × Bool, (a i).eval (fun j => (t j : ℚ)) =
      (minimumTestRationalTable i.1 i.2).eval (fun j => (s j : ℚ))

theorem minimum_nondominant_branch_zero_density {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ) (P : Ideal (MvPolynomial (Fin n) ℚ))
    (hP : minimumTableIdeal < Ideal.comap (aeval a).toRingHom P)
    (r : TestVariable → ℤ) (M : ℤ) (hM : M ≠ 0) :
    MinimumZeroBoxDensity (fun s => minimumComponentHit a P (fun j => r j + M*s j)) := by
  obtain ⟨D,hD,hclose⟩ := minimum_nondominant_branch_obstruction a P hP
  apply minimum_zero_box_density_mono (minimum_polynomial_zero_density_on_progression hD r M hM)
  rintro s ⟨t,ht,hhit⟩
  exact hclose _ _ ht hhit

theorem minimum_high_degree_branch_zero_density (hHilbert : MinimumHilbertRootDensity) {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ) (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0))
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      1 < Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)))
    (r : TestVariable → ℤ) (M : ℤ) (hM : M ≠ 0) :
    MinimumZeroBoxDensity (fun s => minimumComponentHit a P (fun j => r j + M*s j)) := by
  obtain ⟨Q,D,hQ,hdeg,hD,hroot⟩ := minimum_high_degree_branch_test_obstruction a P hdom hsize hdegree
  apply minimum_zero_box_density_mono (minimum_zero_box_density_union
    (minimum_polynomial_zero_density_on_progression hD r M hM)
    (minimum_hilbert_root_density_on_progression hHilbert Q hQ hdeg r M hM))
  rintro s ⟨t,ht,hhit⟩
  by_cases hz : D.eval (fun j => ((r j + M*s j : ℤ) : ℚ)) = 0
  · exact Or.inl hz
  · exact Or.inr (hroot _ _ ht hhit hz)


private theorem minimum_ordinary_progression_coordinate_ne_zero (r : TestVariable → ℤ) (M : ℤ)
    (hM : M ≠ 0) (i : Fin 4) :
    affinePolynomialSubstitution r M (minimumOrdinaryTestCoordinate i) ≠ 0 := by
  let f := algebraMap ℤ ℚ
  let e := affinePolynomialEquiv (fun j => (r j : ℚ)) (M : ℚ) (Int.cast_ne_zero.mpr hM)
  have hbase : (minimumOrdinaryTestCoordinate i).eval minimumOrdinaryBaseInput =
      (![3,-6,5,4] : Fin 4 → ℤ) i := by
    have h := minimum_test_ordinary_base_value
    fin_cases i
    · exact congrArg Quadruple.x h
    · exact congrArg Quadruple.y h
    · exact congrArg Quadruple.z h
    · exact congrArg Quadruple.w h
  have hcoord : minimumOrdinaryTestCoordinate i ≠ 0 := by
    intro h
    rw [h,map_zero] at hbase
    have hn : ∀ j : Fin 4, (![3,-6,5,4] : Fin 4 → ℤ) j ≠ 0 := by decide
    exact hn i hbase.symm
  have hmap := MvPolynomial.map_injective (σ := TestVariable) f (Int.cast_injective (α := ℚ))
  intro h
  have he := congrArg (map f) h
  rw [affinePolynomialSubstitution_map,map_zero] at he
  exact hcoord (hmap (show map f (minimumOrdinaryTestCoordinate i) = map f 0 from
    (e.injective (show e (map f (minimumOrdinaryTestCoordinate i)) = e 0 from
      he.trans (map_zero e).symm)).trans (map_zero _).symm))

/-- After fixing pole congruences, primitive test values still avoid every
set of zero relative density in the progression. -/
theorem minimum_primitive_progression_avoids (hCoprime : MinimumCoprimeValueDensity)
    (r : TestVariable → ℤ) (M : ℤ) (hM : M ≠ 0)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ s : TestVariable → ℤ, ∃ j,
      ¬ (p : ℤ) ∣ (affinePolynomialSubstitution r M (minimumOrdinaryTestCoordinate j)).eval s)
    {Bad : (TestVariable → ℤ) → Prop} (hBad : MinimumZeroBoxDensity Bad) :
    ∃ s : TestVariable → ℤ,
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval (fun i => r i + M*s i)) ∧
      ¬ Bad s := by
  have hpos := hCoprime _ (minimum_ordinary_progression_coordinate_ne_zero r M hM)
    (minimum_ordinary_progression_no_common_factor r M hM) hlocal
  simpa only [affinePolynomialSubstitution_eval] using minimum_positive_box_density_avoids hpos hBad


/-- The prime-divisibility formulation of primitivity supplies the integer
Bézout certificate needed by the finite table maps. -/
theorem minimum_prime_primitive_bezout (q : Quadruple ℤ)
    (hq : minimumPrimePrimitive ![q.x,q.y,q.z,q.w]) :
    ∃ a b c d : ℤ, a*q.x + b*q.y + c*q.z + d*q.w = 1 := by
  let x := Int.gcd q.x q.y
  let y := Int.gcd q.z q.w
  let g := Int.gcd (x : ℤ) (y : ℤ)
  have hdiv (j : Fin 4) : (g : ℤ) ∣ (![q.x,q.y,q.z,q.w] : Fin 4 → ℤ) j := by
    fin_cases j
    · exact (Int.gcd_dvd_left (x : ℤ) (y : ℤ)).trans (Int.gcd_dvd_left q.x q.y)
    · exact (Int.gcd_dvd_left (x : ℤ) (y : ℤ)).trans (Int.gcd_dvd_right q.x q.y)
    · exact (Int.gcd_dvd_right (x : ℤ) (y : ℤ)).trans (Int.gcd_dvd_left q.z q.w)
    · exact (Int.gcd_dvd_right (x : ℤ) (y : ℤ)).trans (Int.gcd_dvd_right q.z q.w)
  have hg : g = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hd
    obtain ⟨j,hj⟩ := hq p hp
    exact hj ((Int.natCast_dvd_natCast.mpr hd).trans (hdiv j))
  let a := Int.gcdA (x : ℤ) (y : ℤ)
  let b := Int.gcdB (x : ℤ) (y : ℤ)
  have he : (g : ℤ) = (x : ℤ)*a + (y : ℤ)*b := Int.gcd_eq_gcd_ab _ _
  rw [hg,Nat.cast_one,show (x : ℤ) = _ from Int.gcd_eq_gcd_ab q.x q.y,
    show (y : ℤ) = _ from Int.gcd_eq_gcd_ab q.z q.w] at he
  refine ⟨Int.gcdA q.x q.y*a,Int.gcdB q.x q.y*a,Int.gcdA q.z q.w*b,Int.gcdB q.z q.w*b,?_⟩
  rw [he]
  ring

end FourCubes.Minimum

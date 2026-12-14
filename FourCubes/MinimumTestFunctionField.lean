module

public import FourCubes.MinimumTestFamily
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

abbrev MinimumTestFunctionFieldAux_E := Eisenstein.IntegerRing

private theorem twice_omega_plus_one_ne_zero {K : Type*} [Field K]
    (f : MinimumTestFunctionFieldAux_E →+* K) (hf : Function.Injective f) : 1 + 2*f QuadraticAlgebra.omega ≠ 0 := by
  have hn : 1 + 2*(QuadraticAlgebra.omega : MinimumTestFunctionFieldAux_E) ≠ 0 := by decide
  simpa only [map_add, map_one, map_mul, map_ofNat, map_zero] using hf.ne hn

private theorem line012_coefficients {K : Type*} [Field K] (ω : K) :
    minimumLineCoefficients ω 0 1 = ![0,0,1+2*ω] ∧
    minimumLineCoefficients ω 2 3 = ![-(1+2*ω),-(1+2*ω),1+2*ω] ∧
    minimumLineCoefficients ω 4 5 = ![-(1+2*ω),1+2*ω,0] := by
  refine ⟨?_,?_,?_⟩ <;> funext k <;> fin_cases k <;>
    simp [minimumLineCoefficients, minimumBasePointValue, minimumBasePoint, eisensteinValue] <;> ring

/-- The full test table generates precisely the field of the exceptional
parameters and the three shifted coordinates over the Eisenstein field. -/
theorem minimum_test_canonical_function_field {K F : Type*} [Field K] [Field F] [Algebra K F]
    (f : MinimumTestFunctionFieldAux_E →+* K) (hf : Function.Injective f)
    (inc : MvPolynomial TestVariable K →ₐ[K] F) (hinc : Function.Injective inc) :
    IntermediateField.adjoin K (Set.range (inc ∘ minimumTestCanonicalGcd f)) =
      IntermediateField.adjoin K (Set.range (fun i : Fin 6 => inc (X (.inl i))) ∪
        Set.range (minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc)) := by
  let ω := f QuadraticAlgebra.omega
  let e (i : Fin 6) := inc (X (.inl i))
  let U := minimumShiftedCoordinate ω inc
  let S := IntermediateField.adjoin K (Set.range (inc ∘ minimumTestCanonicalGcd f))
  let T := IntermediateField.adjoin K (Set.range e ∪ Set.range U)
  change S = T
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨r, rfl⟩
    change inc (minimumTestCanonicalGcd f r) ∈ T
    rw [minimum_test_canonical_eq_cotangent_table f inc hinc r]
    exact (minimumCotangentTable ω inc hinc (minimumTestCotangentIndex r)).property
  · apply IntermediateField.adjoin_le_iff.mpr
    have hrow (r : Fin 11) : inc (minimumTestCanonicalGcd f r) ∈ S :=
      IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩
    have htable (l : Fin 6 ⊕ Fin 5) : inc (minimumCotangentTable ω inc hinc l) ∈ S := by
      obtain ⟨r, rfl⟩ := minimumTestCotangentIndex_bijective.2 l
      rw [← minimum_test_canonical_eq_cotangent_table f inc hinc r]
      exact hrow r
    have he (i : Fin 6) : e i ∈ S := htable (.inl i)
    have line (i j : Fin 6) (h : inc (minimumLinePolynomial ω i j) ∈ S) :
        (∑ k : Fin 3, algebraMap K F (minimumLineCoefficients ω i j k) * U k) ∈ S := by
      let w := ∏ l ∈ (Finset.univ.erase i).erase j, e l
      have hw : w ∈ S := prod_mem (fun l _ => he l)
      have hne : w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l _ =>
        (map_ne_zero_iff inc hinc).mpr (X_ne_zero _))
      have hv : inc (minimumLinePolynomial ω i j) =
          w * ∑ k : Fin 3, algebraMap K F (minimumLineCoefficients ω i j k) * U k :=
        minimum_line_polynomial_image ω inc hinc i j
      have hh := S.div_mem h hw
      rw [hv, mul_comm w, mul_div_cancel_right₀ _ hne] at hh
      exact hh
    obtain ⟨h01,h23,h45⟩ := line012_coefficients ω
    let δ := algebraMap K F (1+2*ω)
    have hδ : δ ∈ S := S.algebraMap_mem _
    have hδ0 : δ ≠ 0 :=
      (map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr
        (twice_omega_plus_one_ne_zero f hf)
    have hnorm (w : F) (h : δ*w ∈ S) : w ∈ S := by
      have hh := S.div_mem h hδ
      rwa [mul_comm δ, mul_div_cancel_right₀ _ hδ0] at hh
    have hc : U 2 ∈ S := by
      apply hnorm
      have h := line 0 1 (htable (.inr 0))
      simpa [h01, Fin.sum_univ_succ, δ] using h
    have hs : U 0 + U 1 - U 2 ∈ S := by
      apply hnorm
      have h := S.neg_mem (line 2 3 (htable (.inr 1)))
      have hlin : -(∑ k : Fin 3, algebraMap K F (minimumLineCoefficients ω 2 3 k) * U k) =
          δ*(U 0 + U 1 - U 2) := by
        simp [h23, Fin.sum_univ_succ, δ]
        ring
      exact hlin ▸ h
    have hd : U 0 - U 1 ∈ S := by
      apply hnorm
      have h := S.neg_mem (line 4 5 (htable (.inr 2)))
      have hlin : -(∑ k : Fin 3, algebraMap K F (minimumLineCoefficients ω 4 5 k) * U k) =
          δ*(U 0 - U 1) := by
        simp [h45, Fin.sum_univ_succ, δ]
        ring
      exact hlin ▸ h
    have htwoK : (2 : K) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using hf.ne (show (2 : MinimumTestFunctionFieldAux_E) ≠ 0 by decide)
    have htwo : (2 : F) ∈ S := map_ofNat (algebraMap K F) 2 ▸ S.algebraMap_mem 2
    have htwo0 : (2 : F) ≠ 0 := by
      simpa only [map_ofNat, map_zero] using (algebraMap K F).injective.ne htwoK
    have hab : U 0 + U 1 ∈ S := by
      have h := S.add_mem hs hc
      rwa [sub_add_cancel] at h
    have ha : U 0 ∈ S := by
      have h := S.div_mem (S.add_mem hab hd) htwo
      have eq : (U 0 + U 1 + (U 0 - U 1))/2 = U 0 := by field_simp; ring
      exact eq ▸ h
    have hb : U 1 ∈ S := by
      have h := S.sub_mem hab ha
      rwa [add_sub_cancel_left] at h
    rintro _ (⟨i,rfl⟩ | ⟨k,rfl⟩)
    · exact he i
    · fin_cases k <;> first | exact ha | exact hb | exact hc

/-- Over the Eisenstein coefficient field the table generates a rational
function field in nine variables. -/
noncomputable def minimum_test_canonical_rational_function_field {K : Type*} [Field K]
    (f : MinimumTestFunctionFieldAux_E →+* K) (hf : Function.Injective f) :
    let A := MvPolynomial TestVariable K
    let F := FractionRing A
    let inc := IsScalarTower.toAlgHom K A F
    FractionRing (MvPolynomial (Fin 6 ⊕ Fin 3) K) ≃ₐ[K]
      IntermediateField.adjoin K (Set.range (inc ∘ minimumTestCanonicalGcd f)) := by
  dsimp only
  let A := MvPolynomial TestVariable K
  let F := FractionRing A
  let inc := IsScalarTower.toAlgHom K A F
  let e (i : Fin 6) := inc (X (.inl i))
  let U := minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc
  let j : Fin 6 ⊕ Fin 3 → TestVariable := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  have hj : Function.Injective j := by
    rintro (i | i) (k | k) h <;> simp [j] at h ⊢ <;> exact h
  have h := (minimum_shifted_variables_independent f).comp j hj
  have hind : AlgebraicIndependent K (Sum.elim e U) := by
    convert h using 1
    funext i
    cases i <;> rfl
  have hrange : Set.range (Sum.elim e U) = Set.range e ∪ Set.range U := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with i | i
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hinc : Function.Injective inc := IsFractionRing.injective A F
  rw [minimum_test_canonical_function_field f hf inc hinc, ← hrange]
  exact hind.aevalEquivField

/-- After extending coefficients to the Eisenstein field, the table
coordinates and the six y variables are independent generators of the
ambient function field. They exhibit the relative pure extension. -/
theorem minimum_test_canonical_pure_extension {K : Type*} [Field K]
    (f : MinimumTestFunctionFieldAux_E →+* K) (hf : Function.Injective f) :
    let A := MvPolynomial TestVariable K
    let F := FractionRing A
    let inc := IsScalarTower.toAlgHom K A F
    let y (i : Fin 6) := inc (X (.inr (.inl i)))
    let coords := Sum.elim (fun i : Fin 6 => inc (X (.inl i)))
      (minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc)
    AlgebraicIndependent K (Sum.elim y coords) ∧
      IntermediateField.adjoin K (Set.range coords) =
        IntermediateField.adjoin K (Set.range (inc ∘ minimumTestCanonicalGcd f)) ∧
      IntermediateField.adjoin K (Set.range coords ∪ Set.range y) = ⊤ := by
  dsimp only
  let A := MvPolynomial TestVariable K
  let F := FractionRing A
  let inc := IsScalarTower.toAlgHom K A F
  let ω := f QuadraticAlgebra.omega
  let e (i : Fin 6) := inc (X (.inl i))
  let y (i : Fin 6) := inc (X (.inr (.inl i)))
  let U := minimumShiftedCoordinate ω inc
  let coords := Sum.elim e U
  have hrs : Set.range coords = Set.range e ∪ Set.range U := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      rcases i with i | i
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩
  have hinc : Function.Injective inc := IsFractionRing.injective A F
  let j : Fin 6 ⊕ (Fin 6 ⊕ Fin 3) → TestVariable :=
    Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  have hj : Function.Injective j := by
    rintro (i | (i | i)) (k | (k | k)) h <;> simp [j] at h ⊢ <;> exact h
  have hind : AlgebraicIndependent K (Sum.elim y coords) := by
    have h := (minimum_shifted_variables_independent f).comp j hj
    convert h using 1
    funext i
    rcases i with i | (i | i) <;> rfl
  refine ⟨hind, ?_, ?_⟩
  · rw [minimum_test_canonical_function_field f hf inc hinc, hrs]
  let T₀ := IntermediateField.adjoin K (Set.range coords ∪ Set.range y)
  have he (i : Fin 6) : e i ∈ T₀ := IntermediateField.subset_adjoin _ _ (Or.inl ⟨Sum.inl i,rfl⟩)
  have hU (k : Fin 3) : U k ∈ T₀ := IntermediateField.subset_adjoin _ _ (Or.inl ⟨Sum.inr k,rfl⟩)
  have hyMem (i : Fin 6) : y i ∈ T₀ := IntermediateField.subset_adjoin _ _ (Or.inr ⟨i,rfl⟩)
  have hX (i : TestVariable) : inc (X i) ∈ T₀ := by
    rcases i with i | (i | k)
    · exact he i
    · exact hyMem i
    · have hv : (∑ j : Fin 6, algebraMap K F (basePointCoordinate ω j k)*y j/e j) ∈ T₀ :=
        sum_mem (fun j _ => T₀.div_mem (T₀.mul_mem (T₀.algebraMap_mem _) (hyMem j)) (he j))
      have h := T₀.sub_mem (hU k) hv
      change (inc (X (.inr (.inr k))) +
        (∑ j : Fin 6, algebraMap K F (basePointCoordinate ω j k)*y j/e j)) -
          (∑ j : Fin 6, algebraMap K F (basePointCoordinate ω j k)*y j/e j) ∈ T₀ at h
      rwa [add_sub_cancel_right] at h
  have hAll (P : A) : inc P ∈ T₀ := by
    induction P using MvPolynomial.induction_on with
    | C c => exact T₀.algebraMap_mem c
    | add P Q hP hQ =>
      rw [map_add]
      exact T₀.add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul]
      exact T₀.mul_mem hP (hX i)
  apply top_unique
  intro z _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A z
  exact T₀.div_mem (hAll a) (hAll b)

/-- Apply the §3 cotangent bound directly to a polynomial inverse of the
actual gcd table whose coordinates lie in the field of that table. -/
theorem minimum_canonical_inverse_requires_eleven_coordinates
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (f : MinimumTestFunctionFieldAux_E →+* K) (hf : Function.Injective f)
    (inc : MvPolynomial TestVariable K →ₐ[K] F) (hinc : Function.Injective inc)
    {n : ℕ} (inverse : Fin n → MvPolynomial TestVariable K)
    (hfield : ∀ i, inc (inverse i) ∈ IntermediateField.adjoin K
      (Set.range (inc ∘ minimumTestCanonicalGcd f)))
    (hfactor : ∀ r, ∃ P : MvPolynomial (Fin n) K,
      minimumTestCanonicalGcd f r = MvPolynomial.aeval inverse P) : 11 ≤ n := by
  let ω := f QuadraticAlgebra.omega
  have hω : ω^2 + ω + 1 = 0 := by
    simpa only [ω, map_pow, map_add, map_one, map_zero] using
      congrArg f (show (QuadraticAlgebra.omega : MinimumTestFunctionFieldAux_E)^2 + QuadraticAlgebra.omega + 1 = 0 by decide)
  let integral (v : Eisenstein ℤ) : MinimumTestFunctionFieldAux_E := ⟨v.re,v.im⟩
  have hint : Function.Injective integral := by
    intro u v huv
    cases u
    cases v
    simp only [integral, QuadraticAlgebra.mk.injEq] at huv
    simp only [Eisenstein.mk.injEq]
    exact huv
  have hbase : Function.Injective (eisensteinValue ω) := by
    have he (v : Eisenstein ℤ) : eisensteinValue ω v = f (integral v) := by
      have hv : (v.re : MinimumTestFunctionFieldAux_E) + (v.im : MinimumTestFunctionFieldAux_E)*QuadraticAlgebra.omega = integral v := by
        apply QuadraticAlgebra.ext <;> simp [integral, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      conv_rhs => rw [← hv]
      simp [eisensteinValue, ω]
    exact fun a b h => hint (hf ((he a).symm.trans (h.trans (he b))))
  let g (i : Fin n) : minimumIntersection ω inc :=
    ⟨inverse i, by
      have h := hfield i
      rw [minimum_test_canonical_function_field f hf inc hinc] at h
      exact h⟩
  apply minimum_table_requires_eleven_coordinates ω inc hω hbase hinc g
  intro l
  obtain ⟨r, rfl⟩ := minimumTestCotangentIndex_bijective.2 l
  obtain ⟨P, hP⟩ := hfactor r
  refine ⟨P, Subtype.ext ?_⟩
  rw [← minimum_test_canonical_eq_cotangent_table f inc hinc r, hP]
  change MvPolynomial.aeval inverse P =
    (Subalgebra.val (minimumIntersection ω inc)).comp (MvPolynomial.aeval g) P
  rw [MvPolynomial.comp_aeval]
  rfl

/-- The ordinary test family has no common nonconstant divisor over ℚ.
This supplies the polynomial hypothesis of the primitive-value theorem. -/
theorem minimum_test_ordinary_no_rational_common_factor (p : MvPolynomial TestVariable ℚ)
    (hx : p ∣ map (Int.castRingHom ℚ) minimumTestHOrdinary.x)
    (hy : p ∣ map (Int.castRingHom ℚ) minimumTestHOrdinary.y)
    (hz : p ∣ map (Int.castRingHom ℚ) minimumTestHOrdinary.z)
    (hw : p ∣ map (Int.castRingHom ℚ) minimumTestHOrdinary.w) : IsUnit p := by
  let K := FractionRing MinimumTestFunctionFieldAux_E
  let f : MinimumTestFunctionFieldAux_E →+* K := algebraMap MinimumTestFunctionFieldAux_E K
  let g : ℚ →+* K := Rat.castHom K
  have hg : Function.Injective g := Rat.cast_injective
  have hc (q : MvPolynomial TestVariable ℤ) :
      map g (map (Int.castRingHom ℚ) q) = map (Int.castRingHom K) q := by
    have hi : g.comp (Int.castRingHom ℚ) = Int.castRingHom K := by
      apply RingHom.ext
      intro i
      exact map_intCast g i
    rw [MvPolynomial.map_map, hi]
  have hd (q : MvPolynomial TestVariable ℤ) (h : p ∣ map (Int.castRingHom ℚ) q) :
      map g p ∣ map (Int.castRingHom K) q := hc q ▸ map_dvd (map g) h
  have hu := minimum_test_ordinary_no_common_factor f (IsFractionRing.injective MinimumTestFunctionFieldAux_E K) (map g p)
    (hd _ hx) (hd _ hy) (hd _ hz) (hd _ hw)
  obtain ⟨c, hunit, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  have hcoeff : g p.constantCoeff = c := by
    simpa only [constantCoeff_map, constantCoeff_C] using congrArg constantCoeff he
  have hp : p = C p.constantCoeff := (map_injective g hg) (by rw [he, map_C, hcoeff])
  have hnonzero : p.constantCoeff ≠ 0 := by
    intro hz
    exact hunit.ne_zero (by rw [← hcoeff, hz, map_zero])
  exact hp ▸ hnonzero.isUnit.map C

end FourCubes.Minimum

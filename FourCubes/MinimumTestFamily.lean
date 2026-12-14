module

public import FourCubes.MinimumGcdTable
public import FourCubes.MinimumIntersection
public import FourCubes.MinimumGradedSquare
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial

abbrev MinimumTestFamilyAux_E := Eisenstein.IntegerRing

/-- The common denominator of the three shifted coordinates. -/
noncomputable def minimumTestL (R : Type*) [CommRing R] : MvPolynomial TestVariable R :=
  ∏ i : Fin 6, X (.inl i)

def MinimumTestFamilyAux_integralBaseCoordinate (j : Fin 6) : Fin 3 → MinimumTestFamilyAux_E :=
  let b := integralMinimumBasePoint j
  ![b.a,b.b,b.c]

noncomputable def MinimumTestFamilyAux_minimumTestVCoord (k : Fin 3) : MvPolynomial TestVariable MinimumTestFamilyAux_E :=
  minimumTestL MinimumTestFamilyAux_E * X (.inr (.inr k)) +
    ∑ j : Fin 6, (∏ l ∈ Finset.univ.erase j, X (.inl l)) * X (.inr (.inl j)) *
      C (MinimumTestFamilyAux_integralBaseCoordinate j k)

/-- The cleared triple V of §2 in the independent Eisenstein variables. -/
noncomputable def minimumTestV : Triple (MvPolynomial TestVariable MinimumTestFamilyAux_E) :=
  ⟨MinimumTestFamilyAux_minimumTestVCoord 0, MinimumTestFamilyAux_minimumTestVCoord 1, MinimumTestFamilyAux_minimumTestVCoord 2⟩

private theorem test_cubic_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Triple R) :
    (cubic v).map f = cubic ⟨f v.a, f v.b, f v.c⟩ := by
  apply Quadruple.ext <;> simp [Quadruple.map, cubic, map_ofNat]

private theorem test_cubic_scale {R : Type*} [CommRing R] (s : R) (v : Triple R) :
    cubic ⟨s*v.a, s*v.b, s*v.c⟩ = (cubic v).scale (s^3) := by
  apply Quadruple.ext <;> simp [cubic, Quadruple.scale] <;> ring

private theorem integral_base_point_cubic_zero :
    ∀ i : Fin 6, cubic (integralMinimumBasePoint i) = Quadruple.mk 0 0 0 0 := by
  intro i
  fin_cases i <;> exact rfl

private theorem minimumTestV_mod_e {S : Type*} [CommRing S] (i : Fin 6)
    (q : MvPolynomial TestVariable MinimumTestFamilyAux_E →+* S) (hq : q (X (.inl i)) = 0) :
    let b := integralMinimumBasePoint i
    let s := q ((∏ l ∈ Finset.univ.erase i, X (.inl l)) * X (.inr (.inl i)))
    (⟨q minimumTestV.a, q minimumTestV.b, q minimumTestV.c⟩ : Triple S) =
      ⟨s*q (C b.a), s*q (C b.b), s*q (C b.c)⟩ := by
  dsimp only
  have hL : q (minimumTestL MinimumTestFamilyAux_E) = 0 := by
    rw [minimumTestL, map_prod]
    exact Finset.prod_eq_zero (f := fun j => q (X (.inl j))) (Finset.mem_univ i) hq
  have h (k : Fin 3) : q (MinimumTestFamilyAux_minimumTestVCoord k) =
      q ((∏ l ∈ Finset.univ.erase i, X (.inl l)) * X (.inr (.inl i))) *
        q (C (MinimumTestFamilyAux_integralBaseCoordinate i k)) := by
    simp only [MinimumTestFamilyAux_minimumTestVCoord, map_add, map_sum, map_mul, hL, zero_mul, zero_add]
    apply Finset.sum_eq_single i
    · intro j _ hj
      have hz : q (∏ l ∈ Finset.univ.erase j, X (.inl l)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (f := fun l => q (X (.inl l)))
          (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩) hq
      rw [hz, zero_mul, zero_mul]
    · simp
  rw [Triple.mk.injEq]
  exact ⟨h 0, h 1, h 2⟩

private theorem cubic_scaled_base_point_zero {R : Type*} [CommRing R]
    (f : MinimumTestFamilyAux_E →+* R) (i : Fin 6) (s : R) :
    let b := integralMinimumBasePoint i
    cubic ⟨s*f b.a, s*f b.b, s*f b.c⟩ = Quadruple.mk 0 0 0 0 := by
  dsimp only
  let b := integralMinimumBasePoint i
  let v : Triple R := ⟨f b.a, f b.b, f b.c⟩
  refine (test_cubic_scale s v).trans ?_
  have h : (cubic b).map f = cubic v := test_cubic_map f b
  rw [← h, show cubic b = _ from integral_base_point_cubic_zero i]
  simp [Quadruple.map, Quadruple.scale]

private theorem minimumTestV_cubic_mod_e {S : Type*} [CommRing S] (i : Fin 6)
    (q : MvPolynomial TestVariable MinimumTestFamilyAux_E →+* S) (hq : q (X (.inl i)) = 0) :
    (cubic minimumTestV).map q = Quadruple.mk 0 0 0 0 := by
  let s := q ((∏ l ∈ Finset.univ.erase i, X (.inl l)) * X (.inr (.inl i)))
  have h := test_cubic_map q minimumTestV
  have hv : (⟨q minimumTestV.a, q minimumTestV.b, q minimumTestV.c⟩ : Triple S) =
      ⟨s*q (C (integralMinimumBasePoint i).a), s*q (C (integralMinimumBasePoint i).b),
        s*q (C (integralMinimumBasePoint i).c)⟩ := minimumTestV_mod_e i q hq
  exact h.trans ((congrArg cubic hv).trans (cubic_scaled_base_point_zero (q.comp C) i s))

/-- In each coordinate of F(V), the six independent exceptional variables
divide the polynomial simultaneously. -/
theorem minimumTestL_dvd_cubic :
    ∀ coord : Fin 4,
      minimumTestL MinimumTestFamilyAux_E ∣ ![(cubic minimumTestV).x, (cubic minimumTestV).y,
        (cubic minimumTestV).z, (cubic minimumTestV).w] coord := by
  intro coord
  apply Fintype.prod_dvd_of_isRelPrime
  · intro i j hij
    have hp : Prime (X (.inl i) : MvPolynomial TestVariable MinimumTestFamilyAux_E) := X_prime
    exact hp.irreducible.isRelPrime_iff_not_dvd.mpr (fun h => hij (Sum.inl.inj (X_dvd_X.mp h)))
  · intro i
    let I : Ideal (MvPolynomial TestVariable MinimumTestFamilyAux_E) := Ideal.span {X (.inl i)}
    let q := Ideal.Quotient.mk I
    have hq : q (X (.inl i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := minimumTestV_cubic_mod_e (S := MvPolynomial TestVariable MinimumTestFamilyAux_E ⧸ I) i q hq
    fin_cases coord
    · exact congrArg Quadruple.x h
    · exact congrArg Quadruple.y h
    · exact congrArg Quadruple.z h
    · exact congrArg Quadruple.w h

/-- The polynomial test family H = F(V)/L over the Eisenstein integers in
the independent variables. -/
noncomputable def minimumTestH : Quadruple (MvPolynomial TestVariable MinimumTestFamilyAux_E) :=
  ⟨(minimumTestL_dvd_cubic 0).choose, (minimumTestL_dvd_cubic 1).choose,
    (minimumTestL_dvd_cubic 2).choose, (minimumTestL_dvd_cubic 3).choose⟩

theorem minimumTestH_mul_L : minimumTestH.scale (minimumTestL MinimumTestFamilyAux_E) = cubic minimumTestV := by
  apply Quadruple.ext
  · exact (minimumTestL_dvd_cubic 0).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 1).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 2).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 3).choose_spec.symm

theorem minimumTestH_cubeSum : minimumTestH.cubeSum = 0 := by
  have h : (minimumTestL MinimumTestFamilyAux_E)^3 * minimumTestH.cubeSum = 0 := by
    rw [← Quadruple.cubeSum_scale, minimumTestH_mul_L, cubic_cubeSum]
  have hL : minimumTestL MinimumTestFamilyAux_E ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hL)

private theorem test_scale_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) (Q : Quadruple R) :
    (Q.scale s).map f = (Q.map f).scale (f s) := by
  apply Quadruple.ext <;> simp [Quadruple.scale, Quadruple.map]

/-- The test point s₀, with eᵢ = 1, yᵢ = 0 and Z = (1,-1,-1). -/
def minimumTestBaseInput : TestVariable → MinimumTestFamilyAux_E
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr k) => ![1,-1,-1] k

/-- The value at s₀ supplies the primitive residue and the four nonzero
sums used in the inert-prime argument. -/
theorem minimumTestH_base_value :
    minimumTestH.map (eval minimumTestBaseInput) = ⟨3,-6,5,4⟩ := by
  have hL : eval minimumTestBaseInput (minimumTestL MinimumTestFamilyAux_E) = 1 := by
    simp [minimumTestL, minimumTestBaseInput, map_prod]
  have hV (k : Fin 3) : eval minimumTestBaseInput (MinimumTestFamilyAux_minimumTestVCoord k) = ![1,-1,-1] k := by
    simp [MinimumTestFamilyAux_minimumTestVCoord, hL, minimumTestBaseInput, map_mul, map_sum]
  have h := congrArg (Quadruple.map (eval minimumTestBaseInput)) minimumTestH_mul_L
  rw [test_scale_map (eval minimumTestBaseInput), hL, test_cubic_map (eval minimumTestBaseInput)] at h
  change (minimumTestH.map (eval minimumTestBaseInput)).scale 1 =
      cubic ⟨eval minimumTestBaseInput (MinimumTestFamilyAux_minimumTestVCoord 0),
        eval minimumTestBaseInput (MinimumTestFamilyAux_minimumTestVCoord 1), eval minimumTestBaseInput (MinimumTestFamilyAux_minimumTestVCoord 2)⟩ at h
  simp only [Quadruple.scale, one_mul, hV] at h
  exact h.trans (by rfl)

theorem minimumTestH_base_primitive (d : MinimumTestFamilyAux_E)
    (hx : d ∣ (minimumTestH.map (eval minimumTestBaseInput)).x)
    (hz : d ∣ (minimumTestH.map (eval minimumTestBaseInput)).z) : d ∣ 1 := by
  rw [minimumTestH_base_value] at hx hz
  exact (show 2*(3 : MinimumTestFamilyAux_E)-5 = 1 by decide) ▸ dvd_sub (dvd_mul_of_dvd_right hx 2) hz

section ShiftedCoordinates

noncomputable def MinimumTestFamilyAux_testChartShift {F : Type*} [Field F]
    (g : MinimumTestFamilyAux_E →+* F) (e y : Fin 6 → F) (k : Fin 3) : F :=
  ∑ j : Fin 6, y j * g (MinimumTestFamilyAux_integralBaseCoordinate j k) / e j

noncomputable def MinimumTestFamilyAux_testChartWith {F : Type*} [Field F] (g : MinimumTestFamilyAux_E →+* F) (e y : Fin 6 → F) :
    MvPolynomial TestVariable MinimumTestFamilyAux_E →+* MvPolynomial (Fin 3) F :=
  eval₂Hom (C.comp g) fun
    | .inl j => C (e j)
    | .inr (.inl j) => C (y j)
    | .inr (.inr k) => X k - C (MinimumTestFamilyAux_testChartShift g e y k)

/-- Coefficient field keeping the twelve e and y coordinates independent. -/
abbrev MinimumTestCoefficients := FractionRing (MvPolynomial (Fin 6 ⊕ Fin 6) MinimumTestFamilyAux_E)

abbrev MinimumTestFamilyAux_TestK := MinimumTestCoefficients

noncomputable def MinimumTestFamilyAux_testCoeff : MvPolynomial (Fin 6 ⊕ Fin 6) MinimumTestFamilyAux_E →+* MinimumTestFamilyAux_TestK :=
  algebraMap _ _

noncomputable def MinimumTestFamilyAux_testE (j : Fin 6) : MinimumTestFamilyAux_TestK := MinimumTestFamilyAux_testCoeff (X (.inl j))

noncomputable def MinimumTestFamilyAux_testY (j : Fin 6) : MinimumTestFamilyAux_TestK := MinimumTestFamilyAux_testCoeff (X (.inr j))

noncomputable def MinimumTestFamilyAux_testScalar : MinimumTestFamilyAux_E →+* MinimumTestFamilyAux_TestK := MinimumTestFamilyAux_testCoeff.comp C

private theorem testCoeff_injective : Function.Injective MinimumTestFamilyAux_testCoeff :=
  IsFractionRing.injective _ _

private theorem testScalar_injective : Function.Injective MinimumTestFamilyAux_testScalar :=
  testCoeff_injective.comp (C_injective _ _)

private theorem testE_ne_zero (j : Fin 6) : MinimumTestFamilyAux_testE j ≠ 0 :=
  (map_ne_zero_iff MinimumTestFamilyAux_testCoeff testCoeff_injective).mpr (X_ne_zero _)

noncomputable def MinimumTestFamilyAux_testShift (k : Fin 3) : MinimumTestFamilyAux_TestK :=
  MinimumTestFamilyAux_testChartShift MinimumTestFamilyAux_testScalar MinimumTestFamilyAux_testE MinimumTestFamilyAux_testY k

/-- Regard e and y as coefficients and take U as the independent triple.
Substitute Z = U − ∑ bᵢ yᵢ/eᵢ. -/
noncomputable def minimumTestToShifted :
    MvPolynomial TestVariable MinimumTestFamilyAux_E →+* MvPolynomial (Fin 3) MinimumTestCoefficients :=
  MinimumTestFamilyAux_testChartWith MinimumTestFamilyAux_testScalar MinimumTestFamilyAux_testE MinimumTestFamilyAux_testY

def MinimumTestFamilyAux_testSplitVariables : TestVariable ≃ Fin 3 ⊕ (Fin 6 ⊕ Fin 6) :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumComm _ _)

/-- The shifted substitution embeds the test polynomial ring. Its
translation step has the inverse given by adding the same shift. -/
theorem minimumTestToShifted_injective : Function.Injective minimumTestToShifted := by
  let A := MvPolynomial (Fin 3) MinimumTestFamilyAux_TestK
  let shift : A →+* A := eval₂Hom C fun k => X k - C (MinimumTestFamilyAux_testShift k)
  let unshift : A →+* A := eval₂Hom C fun k => X k + C (MinimumTestFamilyAux_testShift k)
  have shiftC (a : MinimumTestFamilyAux_TestK) : shift (C a) = C a := eval₂Hom_C _ _ _
  have unshiftC (a : MinimumTestFamilyAux_TestK) : unshift (C a) = C a := eval₂Hom_C _ _ _
  have shiftX (k : Fin 3) : shift (X k) = X k - C (MinimumTestFamilyAux_testShift k) := eval₂Hom_X' _ _ _
  have unshiftX (k : Fin 3) : unshift (X k) = X k + C (MinimumTestFamilyAux_testShift k) := eval₂Hom_X' _ _ _
  have hinv : unshift.comp shift = RingHom.id A := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, shiftC, unshiftC, RingHom.id_apply]
    · intro k
      rw [RingHom.comp_apply, shiftX, map_sub, unshiftX, unshiftC, RingHom.id_apply, add_sub_cancel_right]
  have hs : Function.Injective shift :=
    (show Function.LeftInverse unshift shift from DFunLike.congr_fun hinv).injective
  let split := (sumRingEquiv MinimumTestFamilyAux_E (Fin 3) (Fin 6 ⊕ Fin 6)).toRingHom.comp
    (renameEquiv MinimumTestFamilyAux_E MinimumTestFamilyAux_testSplitVariables).toRingHom
  let extend := map (σ := Fin 3) MinimumTestFamilyAux_testCoeff
  have he : minimumTestToShifted = shift.comp (extend.comp split) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change minimumTestToShifted (C a) = shift (extend (sumRingEquiv MinimumTestFamilyAux_E _ _ (rename MinimumTestFamilyAux_testSplitVariables (C a))))
      simp [minimumTestToShifted, MinimumTestFamilyAux_testChartWith, shiftC, extend, sumRingEquiv_C, MinimumTestFamilyAux_testScalar]
    · intro i
      change minimumTestToShifted (X i) = shift (extend (sumRingEquiv MinimumTestFamilyAux_E _ _ (rename MinimumTestFamilyAux_testSplitVariables (X i))))
      rcases i with i | (i | i) <;>
        simp [minimumTestToShifted, MinimumTestFamilyAux_testChartWith, MinimumTestFamilyAux_testShift, shiftC, shiftX, extend, MinimumTestFamilyAux_testSplitVariables,
          sumRingEquiv_X_inl, sumRingEquiv_X_inr, MinimumTestFamilyAux_testE, MinimumTestFamilyAux_testY]
  rw [he]
  exact hs.comp ((map_injective MinimumTestFamilyAux_testCoeff testCoeff_injective).comp
    ((sumRingEquiv MinimumTestFamilyAux_E (Fin 3) (Fin 6 ⊕ Fin 6)).injective.comp (renameEquiv MinimumTestFamilyAux_E MinimumTestFamilyAux_testSplitVariables).injective))

noncomputable def MinimumTestFamilyAux_testLValue : MinimumTestFamilyAux_TestK := ∏ j : Fin 6, MinimumTestFamilyAux_testE j

private theorem testLValue_ne_zero : MinimumTestFamilyAux_testLValue ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun j _ => testE_ne_zero j)

variable {F : Type*} [Field F] (g : MinimumTestFamilyAux_E →+* F) (e y : Fin 6 → F)

private theorem testChartWith_L :
    MinimumTestFamilyAux_testChartWith g e y (minimumTestL MinimumTestFamilyAux_E) = C (∏ j, e j) := by
  simp only [minimumTestL, map_prod, MinimumTestFamilyAux_testChartWith, eval₂Hom_X']

private theorem testChartWith_VCoord (he : ∀ j, e j ≠ 0) (k : Fin 3) :
    MinimumTestFamilyAux_testChartWith g e y (MinimumTestFamilyAux_minimumTestVCoord k) = C (∏ j, e j) * X k := by
  simp only [MinimumTestFamilyAux_minimumTestVCoord, map_add, map_mul, map_sum, map_prod]
  rw [testChartWith_L]
  simp only [MinimumTestFamilyAux_testChartWith, eval₂Hom_X', eval₂Hom_C, RingHom.comp_apply]
  rw [← map_prod C]
  rw [mul_sub, sub_add, sub_eq_self]
  rw [MinimumTestFamilyAux_testChartShift, map_sum, Finset.mul_sum]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro j hj
  rw [← map_prod C, ← map_mul C, ← map_mul C, ← map_mul C]
  congr 1
  rw [show (∏ l, e l) = (∏ l ∈ Finset.univ.erase j, e l) * e j from
    (Finset.prod_erase_mul Finset.univ e hj).symm]
  field_simp [he]

private theorem test_scale_cancel {R : Type*} [CommRing R] [IsDomain R] {s : R}
    (hs : s ≠ 0) {A B : Quadruple R} (h : A.scale s = B.scale s) : A = B := by
  apply Quadruple.ext
  · exact mul_left_cancel₀ hs (congrArg Quadruple.x h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.y h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.z h)
  · exact mul_left_cancel₀ hs (congrArg Quadruple.w h)

private theorem test_scale_scale {R : Type*} [CommRing R] (Q : Quadruple R) (s t : R) :
    (Q.scale t).scale s = Q.scale (s*t) := by
  cases Q
  simp only [Quadruple.scale, mul_assoc]

private theorem testChartWith_H (he : ∀ j, e j ≠ 0) :
    minimumTestH.map (MinimumTestFamilyAux_testChartWith g e y) =
      (cubic ⟨X 0, X 1, X 2⟩).scale (C ((∏ j, e j)^2)) := by
  let L := ∏ j, e j
  let q := MinimumTestFamilyAux_testChartWith g e y
  have h := congrArg (Quadruple.map q) minimumTestH_mul_L
  rw [test_scale_map, testChartWith_L, test_cubic_map] at h
  change (minimumTestH.map q).scale (C L) =
      cubic ⟨q (MinimumTestFamilyAux_minimumTestVCoord 0), q (MinimumTestFamilyAux_minimumTestVCoord 1), q (MinimumTestFamilyAux_minimumTestVCoord 2)⟩ at h
  simp only [q, testChartWith_VCoord g e y he] at h
  rw [test_cubic_scale (C L) ⟨X 0, X 1, X 2⟩] at h
  have hne : (C L : MvPolynomial (Fin 3) F) ≠ 0 :=
    (map_ne_zero_iff C (C_injective _ _)).mpr (Finset.prod_ne_zero_iff.mpr fun j _ => he j)
  have hL : (C L : MvPolynomial (Fin 3) F)^3 = C L * C (L^2) := by
    rw [map_pow]
    ring
  rw [hL, ← test_scale_scale] at h
  exact test_scale_cancel hne h

theorem minimumSelectPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (r : MinimumGcdRow) (Q : Quadruple R) :
    (f (minimumSelectPair ω r Q).1, f (minimumSelectPair ω r Q).2) =
      minimumSelectPair (f ω) r (Q.map f) := by
  have h (i : Fin 4) : f (![Q.x, Q.y, Q.z, Q.w] i) =
      ![(Q.map f).x, (Q.map f).y, (Q.map f).z, (Q.map f).w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, map_add, map_mul, h, pairRoot, map_pow]

theorem minimumSelectPair_scale {R : Type*} [CommRing R] (ω s : R) (r : MinimumGcdRow)
    (Q : Quadruple R) :
    minimumSelectPair ω r (Q.scale s) =
      (s*(minimumSelectPair ω r Q).1, s*(minimumSelectPair ω r Q).2) := by
  have h (i : Fin 4) : ![(Q.scale s).x, (Q.scale s).y, (Q.scale s).z, (Q.scale s).w] i =
      s * ![Q.x, Q.y, Q.z, Q.w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, h]
  apply Prod.ext <;> dsimp only <;> ring

private theorem testChartWith_pair (he : ∀ j, e j ≠ 0) (r : Fin 11) :
    let ω : MvPolynomial TestVariable MinimumTestFamilyAux_E := C QuadraticAlgebra.omega
    let p := minimumSelectPair ω (minimumGcdRow r) minimumTestH
    let c := minimumCubicPair (g QuadraticAlgebra.omega) r
    let q := MinimumTestFamilyAux_testChartWith g e y
    (q p.1, q p.2) = (C ((∏ j, e j)^2) * c.1, C ((∏ j, e j)^2) * c.2) := by
  dsimp only
  have h := minimumSelectPair_map (MinimumTestFamilyAux_testChartWith g e y)
    (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH
  have hω : MinimumTestFamilyAux_testChartWith g e y (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) =
      C (g QuadraticAlgebra.omega) := eval₂Hom_C _ _ _
  rw [hω, testChartWith_H g e y he, minimumSelectPair_scale] at h
  exact h

private theorem minimumTestToShifted_pair (r : Fin 11) :
    let p := minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH
    let c := minimumCubicPair (MinimumTestFamilyAux_testScalar QuadraticAlgebra.omega) r
    (minimumTestToShifted p.1, minimumTestToShifted p.2) =
      (C (MinimumTestFamilyAux_testLValue^2)*c.1, C (MinimumTestFamilyAux_testLValue^2)*c.2) :=
  testChartWith_pair MinimumTestFamilyAux_testScalar MinimumTestFamilyAux_testE MinimumTestFamilyAux_testY testE_ne_zero r

theorem minimum_test_selected_first_ne_zero (r : Fin 11) :
    (minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH).1 ≠ 0 := by
  intro hz
  have h := congrArg Prod.fst (minimumTestToShifted_pair r)
  dsimp only at h
  rw [hz, map_zero] at h
  exact (mul_ne_zero ((map_ne_zero_iff C (C_injective _ _)).mpr (pow_ne_zero _ testLValue_ne_zero))
    (minimum_cubic_first_ne_zero MinimumTestFamilyAux_testScalar testScalar_injective r)) h.symm

/-- After passing to the e,y coefficient field and using U as the
independent triple, the row gcd of H is the corresponding cubic row gcd. -/
theorem minimum_test_shifted_common_divisors (r : Fin 11)
    (g : MvPolynomial (Fin 3) MinimumTestCoefficients) :
    let p := minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E))
      (minimumGcdRow r) minimumTestH
    (g ∣ minimumTestToShifted p.1 ∧ g ∣ minimumTestToShifted p.2) ↔
      g ∣ minimumCubicFactor MinimumTestFamilyAux_testScalar r := by
  dsimp only
  let ω : MvPolynomial TestVariable MinimumTestFamilyAux_E := C QuadraticAlgebra.omega
  let p := minimumSelectPair ω (minimumGcdRow r) minimumTestH
  let c := minimumCubicPair (MinimumTestFamilyAux_testScalar QuadraticAlgebra.omega) r
  have h := minimumTestToShifted_pair r
  have hA : minimumTestToShifted p.1 = C (MinimumTestFamilyAux_testLValue^2) * c.1 := congrArg Prod.fst h
  have hB : minimumTestToShifted p.2 = C (MinimumTestFamilyAux_testLValue^2) * c.2 := congrArg Prod.snd h
  have hu : IsUnit (C (MinimumTestFamilyAux_testLValue^2) : MvPolynomial (Fin 3) MinimumTestFamilyAux_TestK) :=
    (pow_ne_zero 2 testLValue_ne_zero).isUnit.map C
  change (g ∣ minimumTestToShifted p.1 ∧ g ∣ minimumTestToShifted p.2) ↔ _
  rw [hA, hB, hu.dvd_mul_left, hu.dvd_mul_left]
  exact minimum_cubic_common_divisors MinimumTestFamilyAux_testScalar testScalar_injective r g

end ShiftedCoordinates

section ExceptionalPencils

noncomputable def MinimumTestFamilyAux_exceptionalPencilMap (i : Fin 6) (v : Triple MinimumTestFamilyAux_E) :
    MvPolynomial TestVariable MinimumTestFamilyAux_E →+* Polynomial MinimumTestFamilyAux_E :=
  eval₂Hom Polynomial.C fun
    | .inl j => if j = i then Polynomial.X else 1
    | .inr (.inl j) => if j = i then 1 else 0
    | .inr (.inr k) => Polynomial.C (![v.a,v.b,v.c] k)

private theorem exceptionalPencilMap_L (i : Fin 6) (v : Triple MinimumTestFamilyAux_E) :
    MinimumTestFamilyAux_exceptionalPencilMap i v (minimumTestL MinimumTestFamilyAux_E) = Polynomial.X := by
  unfold minimumTestL
  rw [map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [MinimumTestFamilyAux_exceptionalPencilMap, eval₂Hom_X', if_true]
  have he : (∏ j ∈ Finset.univ.erase i, (if j = i then Polynomial.X else 1 : Polynomial MinimumTestFamilyAux_E)) = 1 :=
    Finset.prod_eq_one fun j hj => if_neg (Finset.ne_of_mem_erase hj)
  rw [he, one_mul]

private theorem exceptionalPencilMap_VCoord (i : Fin 6) (v : Triple MinimumTestFamilyAux_E) (k : Fin 3) :
    MinimumTestFamilyAux_exceptionalPencilMap i v (MinimumTestFamilyAux_minimumTestVCoord k) =
      Polynomial.C (MinimumTestFamilyAux_integralBaseCoordinate i k) + Polynomial.X * Polynomial.C (![v.a,v.b,v.c] k) := by
  simp only [MinimumTestFamilyAux_minimumTestVCoord, map_add, map_mul, map_sum, map_prod]
  rw [exceptionalPencilMap_L, add_comm]
  simp only [MinimumTestFamilyAux_exceptionalPencilMap, eval₂Hom_X', eval₂Hom_C]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl]
    have he : (∏ j ∈ Finset.univ.erase i, (if j = i then Polynomial.X else 1 : Polynomial MinimumTestFamilyAux_E)) = 1 :=
      Finset.prod_eq_one fun j hj => if_neg (Finset.ne_of_mem_erase hj)
    simp [he]
  · intro j _ hj
    simp [hj]
  · simp

/-- On the axial specialization, multiplying each evaluated H-row by X
recovers the corresponding original base-point pencil of cubics. -/
private theorem exceptionalPencilMap_pair (r : Fin 11) (i : Fin 6) (v : Triple MinimumTestFamilyAux_E) :
    let q := minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH
    let f := MinimumTestFamilyAux_exceptionalPencilMap i v
    (Polynomial.X*f q.1, Polynomial.X*f q.2) = minimumBasePencil r (integralMinimumBasePoint i) v := by
  dsimp only
  let f := MinimumTestFamilyAux_exceptionalPencilMap i v
  let ω : MvPolynomial TestVariable MinimumTestFamilyAux_E := C QuadraticAlgebra.omega
  have hfω : f ω = Polynomial.C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E) := eval₂Hom_C _ _ _
  have h := congrArg (Quadruple.map f) minimumTestH_mul_L
  rw [test_scale_map f, exceptionalPencilMap_L, test_cubic_map f] at h
  change (minimumTestH.map f).scale Polynomial.X =
    cubic ⟨f (MinimumTestFamilyAux_minimumTestVCoord 0), f (MinimumTestFamilyAux_minimumTestVCoord 1), f (MinimumTestFamilyAux_minimumTestVCoord 2)⟩ at h
  simp only [f, exceptionalPencilMap_VCoord] at h
  have hp := congrArg (minimumSelectPair (Polynomial.C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E))
    (minimumGcdRow r)) h
  rw [minimumSelectPair_scale] at hp
  have he := minimumSelectPair_map f ω (minimumGcdRow r) minimumTestH
  rw [hfω] at he
  rw [← he] at hp
  exact hp

/-- In the original test polynomial ring the variable eᵢ has common
multiplicity at most one at the designated double point and zero elsewhere. -/
theorem minimum_test_exceptional_upper (r : Fin 11) (i : Fin 6) :
    let q := minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH
    let n := if (minimumGcdRow r).doublePoint = some i then 2 else 1
    ¬ ((X (.inl i))^n ∣ q.1 ∧ (X (.inl i))^n ∣ q.2) := by
  dsimp only
  let n := if (minimumGcdRow r).doublePoint = some i then 2 else 1
  obtain ⟨v, hv⟩ := minimum_base_pencil_nonzero_coefficient r i
  intro ⟨ha,hb⟩
  let f := MinimumTestFamilyAux_exceptionalPencilMap i v
  have hfx : f (X (.inl i)) = Polynomial.X := by simp [f, MinimumTestFamilyAux_exceptionalPencilMap, eval₂Hom_X']
  have hpair := exceptionalPencilMap_pair r i v
  have h₁ := map_dvd f ha
  have h₂ := map_dvd f hb
  rw [map_pow, hfx] at h₁ h₂
  have hA : Polynomial.X^(n+1) ∣ (minimumBasePencil r (integralMinimumBasePoint i) v).1 := by
    have he := congrArg Prod.fst hpair
    rw [← he, pow_succ', mul_dvd_mul_iff_left Polynomial.X_ne_zero]
    exact h₁
  have hB : Polynomial.X^(n+1) ∣ (minimumBasePencil r (integralMinimumBasePoint i) v).2 := by
    have he := congrArg Prod.snd hpair
    rw [← he, pow_succ', mul_dvd_mul_iff_left Polynomial.X_ne_zero]
    exact h₂
  exact hv (Prod.ext (Polynomial.X_pow_dvd_iff.mp hA n (Nat.lt_succ_self n))
    (Polynomial.X_pow_dvd_iff.mp hB n (Nat.lt_succ_self n)))

end ExceptionalPencils

/-- At the designated double point the exceptional variable divides
both row polynomials after clearing L. -/
theorem minimum_test_exceptional_lower (r : Fin 11) (i : Fin 6)
    (hi : (minimumGcdRow r).doublePoint = some i) :
    let q := minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH
    X (.inl i) ∣ q.1 ∧ X (.inl i) ∣ q.2 := by
  let A := MvPolynomial TestVariable MinimumTestFamilyAux_E
  let e : A := X (.inl i)
  let m : A := ∏ l ∈ Finset.univ.erase i, X (.inl l)
  let s : A := m * X (.inr (.inl i))
  let b := integralMinimumBasePoint i
  let I : Ideal A := Ideal.span {e}
  let f : A →+* A ⧸ I := Ideal.Quotient.mk I
  have he : f e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hV := minimumTestV_mod_e (S := A ⧸ I) i f he
  have split (u a : A) (h : f u = f s * f a) : ∃ w, u = s*a + e*w := by
    have hq : f (u-s*a) = 0 := by rw [map_sub, map_mul, h, sub_self]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq)
    exact ⟨w, by linear_combination hw⟩
  obtain ⟨w₁, h₁⟩ := split minimumTestV.a (C b.a) (congrArg Triple.a hV)
  obtain ⟨w₂, h₂⟩ := split minimumTestV.b (C b.b) (congrArg Triple.b hV)
  obtain ⟨w₃, h₃⟩ := split minimumTestV.c (C b.c) (congrArg Triple.c hV)
  have hp : Prime e := X_prime
  have h₂unit : ¬ e ∣ (2 : A) := by
    intro h
    have hd := map_dvd (eval (fun _ : TestVariable => (0 : MinimumTestFamilyAux_E))) h
    have hd' : (0 : MinimumTestFamilyAux_E) ∣ 2 := by simpa only [e, eval_X, map_ofNat] using hd
    exact (show (2 : MinimumTestFamilyAux_E) ≠ 0 by decide) (zero_dvd_iff.mp hd')
  have hc : IsRelPrime (e^2) (2 : A) := (hp.irreducible.isRelPrime_iff_not_dvd.mpr h₂unit).pow_left
  have hg := minimum_row_double_dvd (C : MinimumTestFamilyAux_E →+* A) r i hi ⟨w₁,w₂,w₃⟩ s e hc
  have hv : minimumTestV = ⟨s*C b.a+e*w₁, s*C b.b+e*w₂, s*C b.c+e*w₃⟩ := by
    rw [← h₁, ← h₂, ← h₃]
  change e^2 ∣ (minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r)
      (cubic ⟨s*C b.a+e*w₁, s*C b.b+e*w₂, s*C b.c+e*w₃⟩)).1 ∧
    e^2 ∣ (minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r)
      (cubic ⟨s*C b.a+e*w₁, s*C b.b+e*w₂, s*C b.c+e*w₃⟩)).2 at hg
  rw [← hv, ← minimumTestH_mul_L, minimumSelectPair_scale] at hg
  have hL : minimumTestL MinimumTestFamilyAux_E = e*m := by
    change (∏ l : Fin 6, (X (.inl l) : A)) = _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hem : ¬ e ∣ m := by
    intro h
    obtain ⟨j, hj, hjd⟩ := (hp.dvd_finsetProd_iff (fun j : Fin 6 => X (.inl j))).mp h
    exact Finset.ne_of_mem_erase hj (Sum.inl.inj (X_dvd_X.mp hjd)).symm
  have lower {q : A} (hq : e^2 ∣ minimumTestL MinimumTestFamilyAux_E*q) : e ∣ q := by
    rw [hL, pow_two, mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at hq
    exact (hp.dvd_mul.mp hq).resolve_left hem
  exact ⟨lower hg.1, lower hg.2⟩

/-- All six exceptional variables have the common multiplicities in the
last column of §2, after the common denominator has been removed. -/
theorem minimum_test_exceptional_exact (r : Fin 11) (i : Fin 6) :
    let q := minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH
    ((X (.inl i) ∣ q.1 ∧ X (.inl i) ∣ q.2) ↔ (minimumGcdRow r).doublePoint = some i) ∧
      ¬ ((X (.inl i))^2 ∣ q.1 ∧ (X (.inl i))^2 ∣ q.2) := by
  dsimp only
  have h := minimum_test_exceptional_upper r i
  constructor
  · refine ⟨fun hd => ?_, minimum_test_exceptional_lower r i⟩
    by_contra hi
    exact h (by simpa only [hi, if_false, pow_one] using hd)
  · by_cases hi : (minimumGcdRow r).doublePoint = some i
    · simpa only [hi, if_true] using h
    · intro ⟨ha,hb⟩
      have hbase : (X (.inl i) : MvPolynomial TestVariable MinimumTestFamilyAux_E) ∣ (X (.inl i))^2 :=
        dvd_pow_self _ (by decide)
      exact h (by simpa only [hi, if_false, pow_one] using
        (And.intro (hbase.trans ha) (hbase.trans hb)))

section CoefficientField

variable {K : Type*} [Field K] (f : MinimumTestFamilyAux_E →+* K)

private theorem field_eisenstein (p : Eisenstein ℤ) :
    f (⟨p.re,p.im⟩ : MinimumTestFamilyAux_E) = eisensteinValue (f QuadraticAlgebra.omega) p := by
  rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  change f ((p.re : MinimumTestFamilyAux_E) + (p.im : MinimumTestFamilyAux_E) * QuadraticAlgebra.omega) = _
  simp [eisensteinValue]

private theorem field_eisenstein_injective (hf : Function.Injective f) :
    Function.Injective (eisensteinValue (f QuadraticAlgebra.omega)) := by
  intro a b h
  rw [← field_eisenstein f a, ← field_eisenstein f b] at h
  cases a
  cases b
  simpa only [QuadraticAlgebra.mk.injEq, Eisenstein.mk.injEq] using hf h

private theorem field_omega_relation : (f QuadraticAlgebra.omega)^2 + f QuadraticAlgebra.omega + 1 = 0 := by
  have h : (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)^2 + QuadraticAlgebra.omega + 1 = 0 := by decide
  simpa only [map_pow, map_add, map_one, map_zero] using congrArg f h

private theorem basePointIntegral_eq (i : Fin 6) :
    mapTriple f (integralMinimumBasePoint i) = minimumBasePointValue (f QuadraticAlgebra.omega) i := by
  unfold mapTriple integralMinimumBasePoint minimumBasePointValue
  simp only [field_eisenstein]

private theorem baseCoordinateIntegral_eq (i : Fin 6) (k : Fin 3) :
    f (MinimumTestFamilyAux_integralBaseCoordinate i k) = basePointCoordinate (f QuadraticAlgebra.omega) i k := by
  have h := basePointIntegral_eq f i
  fin_cases k
  · exact congrArg Triple.a h
  · exact congrArg Triple.b h
  · exact congrArg Triple.c h

/-- The test family after extension of coefficients to a field. -/
noncomputable def minimumTestHOver : Quadruple (MvPolynomial TestVariable K) :=
  minimumTestH.map (map f)

/-- The two selected polynomials of a test row over the coefficient field. -/
noncomputable def minimumTestRow (r : Fin 11) :
    MvPolynomial TestVariable K × MvPolynomial TestVariable K :=
  minimumSelectPair (C (f QuadraticAlgebra.omega)) (minimumGcdRow r) (minimumTestHOver f)

private theorem minimumTestL_map : map f (minimumTestL MinimumTestFamilyAux_E) = minimumTestL K := by
  simp [minimumTestL, map_prod]

private theorem minimumTestVCoord_map (k : Fin 3) :
    map f (MinimumTestFamilyAux_minimumTestVCoord k) = minimumShiftedNumerator (f QuadraticAlgebra.omega) k := by
  simp only [MinimumTestFamilyAux_minimumTestVCoord, minimumShiftedNumerator, map_add, map_mul,
    minimumTestL, map_X, map_sum, map_prod, map_C, baseCoordinateIntegral_eq]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem minimumTestHOver_mul_L :
    (minimumTestHOver f).scale (minimumTestL K) = cubic (mapTriple (map f) minimumTestV) := by
  have h := congrArg (Quadruple.map (map f : MvPolynomial TestVariable MinimumTestFamilyAux_E →+* MvPolynomial TestVariable K))
    minimumTestH_mul_L
  rw [test_scale_map, minimumTestL_map, test_cubic_map] at h
  exact h

private theorem lineDet_over_eq (i j : Fin 6) (v : Triple (MvPolynomial TestVariable K)) :
    lineDet (mapTriple (C.comp f) (integralMinimumBasePoint i))
        (mapTriple (C.comp f) (integralMinimumBasePoint j)) v =
      ∑ k : Fin 3, C (minimumLineCoefficients (f QuadraticAlgebra.omega) i j k) *
        ![v.a,v.b,v.c] k := by
  have h (l : Fin 6) : mapTriple (C.comp f) (integralMinimumBasePoint l) =
      mapTriple (C : K →+* MvPolynomial TestVariable K)
        (minimumBasePointValue (f QuadraticAlgebra.omega) l) :=
    congrArg (mapTriple (C : K →+* MvPolynomial TestVariable K)) (basePointIntegral_eq f l)
  rw [h i, h j]
  simp [lineDet, mapTriple, Fin.sum_univ_succ, minimumLineCoefficients]
  ring

private theorem lineDet_testV_eq (i j : Fin 6) (hij : i ≠ j) :
    lineDet (mapTriple (C.comp f) (integralMinimumBasePoint i))
        (mapTriple (C.comp f) (integralMinimumBasePoint j)) (mapTriple (map f) minimumTestV) =
      X (.inl i) * X (.inl j) * minimumLinePolynomial (f QuadraticAlgebra.omega) i j := by
  let A := MvPolynomial TestVariable K
  let F := FractionRing A
  let c : A →ₐ[K] F := IsScalarTower.toAlgHom K A F
  have hc : Function.Injective c := IsFractionRing.injective A F
  have he (k : Fin 3) : ![(mapTriple (map f) minimumTestV).a,
      (mapTriple (map f) minimumTestV).b, (mapTriple (map f) minimumTestV).c] k =
      minimumShiftedNumerator (f QuadraticAlgebra.omega) k := by
    fin_cases k <;> exact minimumTestVCoord_map f _
  have hC (x : K) : c (C x) = algebraMap K F x := c.commutes x
  have hL : ∏ l : Fin 6, c (X (.inl l)) =
      c (X (.inl i)) * c (X (.inl j)) *
        ∏ l ∈ (Finset.univ.erase i).erase j, c (X (.inl l)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  apply hc
  rw [lineDet_over_eq]
  simp only [he, map_sum, map_mul, hC, minimumShiftedNumerator_image _ c hc,
    minimum_line_polynomial_image _ c hc, hL]
  conv_rhs => rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The cleared line polynomial has no exceptional coordinate as a factor.
At a non-endpoint the corresponding y coefficient gives a witness.
At an endpoint the linear form in Z gives a witness. -/
theorem minimum_line_no_exceptional_factor (hf : Function.Injective f)
    (i j k : Fin 6) (hij : i ≠ j) :
    ¬ (X (.inl k) : MvPolynomial TestVariable K) ∣
      minimumLinePolynomial (f QuadraticAlgebra.omega) i j := by
  classical
  let ω := f QuadraticAlgebra.omega
  let slots := (Finset.univ.erase i).erase j
  have value_ne (l : Fin 6) (hil : i ≠ l) (hjl : j ≠ l) :
      (∑ n : Fin 3, minimumLineCoefficients ω i j n * basePointCoordinate ω l n) ≠ 0 :=
    minimum_line_value_at_third_ne_zero ω (field_omega_relation f) (field_eisenstein_injective f hf)
      i j l hij hil hjl
  have eval_zero (s : TestVariable → K) (hs : s (.inl k) = 0)
      (hd : X (.inl k) ∣ minimumLinePolynomial ω i j) :
      eval s (minimumLinePolynomial ω i j) = 0 := by
    have h := map_dvd (eval s) hd
    simpa only [eval_X, hs, zero_dvd_iff] using h
  by_cases hk : k ∈ slots
  · let s : TestVariable → K := Sum.elim (fun l => if l = k then 0 else 1)
      (Sum.elim (fun l => if l = k then 1 else 0) (fun _ => 0))
    have hv : eval s (minimumLinePolynomial ω i j) =
        ∑ n : Fin 3, minimumLineCoefficients ω i j n * basePointCoordinate ω k n := by
      simp only [minimumLinePolynomial, map_add, map_mul, map_prod, map_sum, eval_C, eval_X,
        s, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
      change (∑ l ∈ slots, (∏ m ∈ slots.erase l, (if m = k then 0 else 1 : K)) *
        ((∑ n, minimumLineCoefficients ω i j n * basePointCoordinate ω l n) *
          (if l = k then 1 else 0))) = _
      rw [Finset.sum_eq_single k]
      · have hp : (∏ m ∈ slots.erase k, (if m = k then 0 else 1 : K)) = 1 :=
          Finset.prod_eq_one fun m hm => if_neg (Finset.ne_of_mem_erase hm)
        simp [hp]
      · intro l _ hl
        simp [hl]
      · exact fun hn => (hn hk).elim
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    exact fun hd => value_ne k hki.symm hkj.symm (hv.symm.trans (eval_zero s (by simp [s]) hd))
  · have third : ∀ i j : Fin 6, ∃ l, i ≠ l ∧ j ≠ l := by decide
    obtain ⟨l,hil,hjl⟩ := third i j
    let s : TestVariable → K := Sum.elim (fun l => if l = k then 0 else 1)
      (Sum.elim (fun _ => 0) (basePointCoordinate ω l))
    have hp : (∏ m ∈ slots, (if m = k then 0 else 1 : K)) = 1 :=
      Finset.prod_eq_one fun m hm => if_neg (fun (h : m = k) => hk (h ▸ hm))
    have hv : eval s (minimumLinePolynomial ω i j) =
        ∑ n : Fin 3, minimumLineCoefficients ω i j n * basePointCoordinate ω l n := by
      simp only [minimumLinePolynomial, map_add, map_mul, map_prod, map_sum, eval_C, eval_X,
        s, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      change (∏ m ∈ slots, (if m = k then 0 else 1 : K)) * _ = _
      rw [hp, one_mul]
    exact fun hd => value_ne l hil hjl (hv.symm.trans (eval_zero s (by simp [s]) hd))

/-- Each line coordinate divides both selected test polynomials in the
original fifteen-variable ring over the coefficient field. -/
theorem minimum_test_line_dvd (hf : Function.Injective f) (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) :
    let d := minimumLinePolynomial (f QuadraticAlgebra.omega) i j
    let q := minimumTestRow f r
    d ∣ q.1 ∧ d ∣ q.2 := by
  let A := MvPolynomial TestVariable K
  let v := mapTriple (map f) minimumTestV
  let d := minimumLinePolynomial (f QuadraticAlgebra.omega) i j
  have htwo : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using hf.ne (show (2 : MinimumTestFamilyAux_E) ≠ 0 by decide)
  have h2 : IsUnit (2 : A) := by
    simpa only [map_ofNat] using htwo.isUnit.map (C : K →+* A)
  have htd : IsUnit ((C.comp f : MinimumTestFamilyAux_E →+* A)
      (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection)) := by
    exact ((map_ne_zero_iff f hf).mpr (minimum_lines_transverse r i j hij)).isUnit.map
      (C : K →+* A)
  have hd := minimum_rowPair_line_dvd (C.comp f) h2 r i j hij v htd
  have hdet := lineDet_testV_eq f i j (minimum_line_endpoints_distinct r i j hij)
  dsimp only [v] at hd
  rw [hdet] at hd
  have hrow : minimumRowPair ((C.comp f : MinimumTestFamilyAux_E →+* A) QuadraticAlgebra.omega) (minimumGcdRow r) v =
      (minimumTestL K * (minimumTestRow f r).1, minimumTestL K * (minimumTestRow f r).2) := by
    change minimumSelectPair (C (f QuadraticAlgebra.omega)) (minimumGcdRow r) (cubic v) = _
    rw [← minimumTestHOver_mul_L, minimumSelectPair_scale]
    rfl
  rw [hrow] at hd
  have hrel : IsRelPrime d (minimumTestL K) := by
    apply IsRelPrime.prod_right
    intro k _
    have hp : Prime (X (.inl k) : A) := X_prime
    exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr (minimum_line_no_exceptional_factor f hf i j k
      (minimum_line_endpoints_distinct r i j hij))).symm
  exact ⟨hrel.dvd_of_dvd_mul_left ((dvd_mul_left d _).trans hd.1),
    hrel.dvd_of_dvd_mul_left ((dvd_mul_left d _).trans hd.2)⟩

private theorem minimumTestRow_map (r : Fin 11) :
    let p := minimumSelectPair (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH
    (map f p.1, map f p.2) = minimumTestRow f r := by
  have h := minimumSelectPair_map (map f : MvPolynomial TestVariable MinimumTestFamilyAux_E →+* MvPolynomial TestVariable K)
    (C (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)) (minimumGcdRow r) minimumTestH
  simpa only [map_C, minimumTestRow, minimumTestHOver] using h

noncomputable def MinimumTestFamilyAux_exceptionalPencilOver (i : Fin 6) (v : Triple MinimumTestFamilyAux_E) :
    MvPolynomial TestVariable K →+* Polynomial K :=
  eval₂Hom Polynomial.C fun
    | .inl j => if j = i then Polynomial.X else 1
    | .inr (.inl j) => if j = i then 1 else 0
    | .inr (.inr k) => Polynomial.C (f (![v.a,v.b,v.c] k))

private theorem exceptionalPencilOver_map (i : Fin 6) (v : Triple MinimumTestFamilyAux_E) :
    (MinimumTestFamilyAux_exceptionalPencilOver f i v).comp (map f) =
      (Polynomial.mapRingHom f).comp (MinimumTestFamilyAux_exceptionalPencilMap i v) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [MinimumTestFamilyAux_exceptionalPencilOver, MinimumTestFamilyAux_exceptionalPencilMap, eval₂Hom_C]
  · intro k
    rcases k with k | (k | k)
    · by_cases hk : k = i <;> simp [MinimumTestFamilyAux_exceptionalPencilOver, MinimumTestFamilyAux_exceptionalPencilMap, eval₂Hom_X', hk]
    · by_cases hk : k = i <;> simp [MinimumTestFamilyAux_exceptionalPencilOver, MinimumTestFamilyAux_exceptionalPencilMap, eval₂Hom_X', hk]
    · simp [MinimumTestFamilyAux_exceptionalPencilOver, MinimumTestFamilyAux_exceptionalPencilMap, eval₂Hom_X']

private theorem exceptionalPencilOver_pair (r : Fin 11) (i : Fin 6) (v : Triple MinimumTestFamilyAux_E) :
    let q := minimumTestRow f r
    let h := MinimumTestFamilyAux_exceptionalPencilOver f i v
    let p := minimumBasePencil r (integralMinimumBasePoint i) v
    (Polynomial.X*h q.1, Polynomial.X*h q.2) = (p.1.map f, p.2.map f) := by
  dsimp only
  rw [← minimumTestRow_map f r]
  have h (q : MvPolynomial TestVariable MinimumTestFamilyAux_E) :
      MinimumTestFamilyAux_exceptionalPencilOver f i v (map f q) = (MinimumTestFamilyAux_exceptionalPencilMap i v q).map f :=
    DFunLike.congr_fun (exceptionalPencilOver_map f i v) q
  simp only [h, ← Polynomial.map_X f, ← Polynomial.map_mul]
  exact congrArg (fun q : Polynomial MinimumTestFamilyAux_E × Polynomial MinimumTestFamilyAux_E => (q.1.map f, q.2.map f))
    (exceptionalPencilMap_pair r i v)

/-- The exceptional multiplicities also hold after extension of
coefficients from the Eisenstein integers to a field. -/
theorem minimum_test_exceptional_exact_over (hf : Function.Injective f) (r : Fin 11) (i : Fin 6) :
    let q := minimumTestRow f r
    ((X (.inl i) ∣ q.1 ∧ X (.inl i) ∣ q.2) ↔ (minimumGcdRow r).doublePoint = some i) ∧
      ¬ ((X (.inl i))^2 ∣ q.1 ∧ (X (.inl i))^2 ∣ q.2) := by
  let q := minimumTestRow f r
  let n := if (minimumGcdRow r).doublePoint = some i then 2 else 1
  have upper : ¬ ((X (.inl i))^n ∣ q.1 ∧ (X (.inl i))^n ∣ q.2) := by
    obtain ⟨v,hv⟩ := minimum_base_pencil_nonzero_coefficient r i
    let h := MinimumTestFamilyAux_exceptionalPencilOver f i v
    let p := minimumBasePencil r (integralMinimumBasePoint i) v
    have he : h (X (.inl i)) = Polynomial.X := by simp [h, MinimumTestFamilyAux_exceptionalPencilOver, eval₂Hom_X']
    rintro ⟨ha,hb⟩
    have ha' := map_dvd h ha
    have hb' := map_dvd h hb
    rw [map_pow, he] at ha' hb'
    have hpair : (Polynomial.X*h q.1, Polynomial.X*h q.2) = (p.1.map f, p.2.map f) :=
      exceptionalPencilOver_pair f r i v
    have hpow {a b : Polynomial K} (hab : Polynomial.X*a = b) (hd : Polynomial.X^n ∣ a) :
        b.coeff n = 0 := by
      have hdiv : Polynomial.X^(n+1) ∣ b := by
        rw [← hab, pow_succ', mul_dvd_mul_iff_left Polynomial.X_ne_zero]
        exact hd
      exact Polynomial.X_pow_dvd_iff.mp hdiv n (Nat.lt_succ_self n)
    have hA := hpow (congrArg Prod.fst hpair) ha'
    have hB := hpow (congrArg Prod.snd hpair) hb'
    rw [Polynomial.coeff_map] at hA hB
    exact hv (Prod.ext (hf (hA.trans (map_zero f).symm)) (hf (hB.trans (map_zero f).symm)))
  constructor
  · refine ⟨fun hd => ?_, fun hi => ?_⟩
    · by_contra hi
      exact upper (by simpa only [n, hi, if_false, pow_one] using hd)
    · obtain ⟨ha,hb⟩ := minimum_test_exceptional_lower r i hi
      rw [← minimumTestRow_map f r]
      exact ⟨by simpa only [map_X] using map_dvd (map f) ha,
        by simpa only [map_X] using map_dvd (map f) hb⟩
  · by_cases hi : (minimumGcdRow r).doublePoint = some i
    · simpa only [n, hi, if_true] using upper
    · intro ⟨ha,hb⟩
      have hbase : (X (.inl i) : MvPolynomial TestVariable K) ∣ (X (.inl i))^2 := dvd_pow_self _ (by decide)
      exact upper (by simpa only [n, hi, if_false, pow_one] using
        (And.intro (hbase.trans ha) (hbase.trans hb)))

abbrev MinimumTestFamilyAux_TestParameterRing (K : Type*) [CommRing K] :=
  MvPolynomial (Fin 6 ⊕ Fin 6) K

noncomputable def MinimumTestFamilyAux_testSplit (K : Type*) [CommRing K] :
    MvPolynomial TestVariable K ≃+* MvPolynomial (Fin 3) (MinimumTestFamilyAux_TestParameterRing K) :=
  (renameEquiv K MinimumTestFamilyAux_testSplitVariables).toRingEquiv.trans
    (sumRingEquiv K (Fin 3) (Fin 6 ⊕ Fin 6))

noncomputable def MinimumTestFamilyAux_fieldChart {F : Type*} [Field F] (j : MinimumTestFamilyAux_TestParameterRing K →+* F) :
    MvPolynomial TestVariable K →+* MvPolynomial (Fin 3) F :=
  let c := j.comp C
  let e := fun n => j (X (.inl n))
  let y := fun n => j (X (.inr n))
  eval₂Hom (C.comp c) fun
    | .inl n => C (e n)
    | .inr (.inl n) => C (y n)
    | .inr (.inr k) => X k - C (MinimumTestFamilyAux_testChartShift (c.comp f) e y k)

private theorem fieldChart_map {F : Type*} [Field F] (j : MinimumTestFamilyAux_TestParameterRing K →+* F)
    (p : MvPolynomial TestVariable MinimumTestFamilyAux_E) :
    MinimumTestFamilyAux_fieldChart f j (map f p) =
      MinimumTestFamilyAux_testChartWith ((j.comp C).comp f) (fun n => j (X (.inl n))) (fun n => j (X (.inr n))) p := by
  unfold MinimumTestFamilyAux_fieldChart
  rw [eval₂Hom_map_hom]
  rfl

private theorem fieldChart_row {F : Type*} [Field F] (j : MinimumTestFamilyAux_TestParameterRing K →+* F)
    (he : ∀ n : Fin 6, j (X (.inl n)) ≠ 0) (r : Fin 11) :
    let c := minimumCubicPair (((j.comp C).comp f) QuadraticAlgebra.omega) r
    let L := ∏ n : Fin 6, j (X (.inl n))
    (MinimumTestFamilyAux_fieldChart f j (minimumTestRow f r).1, MinimumTestFamilyAux_fieldChart f j (minimumTestRow f r).2) =
      (C (L^2)*c.1, C (L^2)*c.2) := by
  rw [← minimumTestRow_map f r]
  dsimp only
  rw [fieldChart_map, fieldChart_map]
  exact testChartWith_pair _ _ _ he r

private theorem fieldChart_split {F : Type*} [Field F] (j : MinimumTestFamilyAux_TestParameterRing K →+* F) :
    let shift : MvPolynomial (Fin 3) F →+* MvPolynomial (Fin 3) F :=
      eval₂Hom C fun k => X k - C (MinimumTestFamilyAux_testChartShift ((j.comp C).comp f)
        (fun n => j (X (.inl n))) (fun n => j (X (.inr n))) k)
    MinimumTestFamilyAux_fieldChart f j = shift.comp ((map j).comp (MinimumTestFamilyAux_testSplit K).toRingHom) := by
  dsimp only
  apply MvPolynomial.ringHom_ext
  · intro a
    change MinimumTestFamilyAux_fieldChart f j (C a) =
      eval₂Hom C _ (map j (sumRingEquiv K _ _ (rename MinimumTestFamilyAux_testSplitVariables (C a))))
    simp [MinimumTestFamilyAux_fieldChart, eval₂Hom_C, sumRingEquiv_C]
  · intro i
    change MinimumTestFamilyAux_fieldChart f j (X i) =
      eval₂Hom C _ (map j (sumRingEquiv K _ _ (rename MinimumTestFamilyAux_testSplitVariables (X i))))
    rcases i with i | (i | i) <;>
      simp [MinimumTestFamilyAux_fieldChart, MinimumTestFamilyAux_testSplitVariables, sumRingEquiv_X_inl, sumRingEquiv_X_inr, eval₂Hom_X']

private theorem fieldChart_constant {F : Type*} [Field F] (j : MinimumTestFamilyAux_TestParameterRing K →+* F)
    (hj : Function.Injective j) (p : MvPolynomial TestVariable K) (a : F)
    (h : MinimumTestFamilyAux_fieldChart f j p = C a) :
    MinimumTestFamilyAux_testSplit K p = C ((MinimumTestFamilyAux_testSplit K p).constantCoeff) := by
  let s := MinimumTestFamilyAux_testChartShift ((j.comp C).comp f) (fun n => j (X (.inl n))) (fun n => j (X (.inr n)))
  let shift : MvPolynomial (Fin 3) F →+* MvPolynomial (Fin 3) F := eval₂Hom C (fun k => X k-C (s k))
  let unshift : MvPolynomial (Fin 3) F →+* MvPolynomial (Fin 3) F := eval₂Hom C (fun k => X k+C (s k))
  have hinv : unshift.comp shift = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, shift, unshift, eval₂Hom_C]
    · intro k
      simp only [RingHom.comp_apply, RingHom.id_apply, shift, unshift, eval₂Hom_X', map_sub, eval₂Hom_C,
        add_sub_cancel_right]
  have hshift : shift (map j (MinimumTestFamilyAux_testSplit K p)) = C a := by
    rw [fieldChart_split f j] at h
    exact h
  have hm : map j (MinimumTestFamilyAux_testSplit K p) = C a := by
    have h1 := DFunLike.congr_fun hinv (map j (MinimumTestFamilyAux_testSplit K p))
    rw [RingHom.comp_apply, hshift] at h1
    simpa only [RingHom.id_apply, unshift, eval₂Hom_C] using h1.symm
  have ha : j ((MinimumTestFamilyAux_testSplit K p).constantCoeff) = a := by
    simpa only [constantCoeff_map, constantCoeff_C] using congrArg constantCoeff hm
  apply map_injective j hj
  rw [hm, map_C, ha]

private theorem fieldChart_line {F : Type*} [Field F] (emb : MinimumTestFamilyAux_TestParameterRing K →+* F)
    (he : ∀ n : Fin 6, emb (X (.inl n)) ≠ 0) (r : Fin 11) (i j : Fin 6)
    (hline : (minimumGcdRow r).linePair = some (i,j)) :
    MinimumTestFamilyAux_fieldChart f emb (minimumLinePolynomial (f QuadraticAlgebra.omega) i j) =
      C (∏ n ∈ (Finset.univ.erase i).erase j, emb (X (.inl n))) *
        minimumCubicFactor ((emb.comp C).comp f) r := by
  let q := MinimumTestFamilyAux_fieldChart f emb
  let e (n : Fin 6) := emb (X (.inl n))
  let y (n : Fin 6) := emb (X (.inr n))
  let g := (emb.comp C).comp f
  let L := ∏ n, e n
  have hij := minimum_line_endpoints_distinct r i j hline
  have hL : L = e i * e j * ∏ n ∈ (Finset.univ.erase i).erase j, e n := by
    unfold L
    rw [← Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) e (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  have hq (n : Fin 6) : q (X (.inl n)) = C (e n) := by
    simp only [q, MinimumTestFamilyAux_fieldChart, eval₂Hom_X', e]
  have hbase (b : Triple MinimumTestFamilyAux_E) : mapTriple q (mapTriple (C.comp f) b) = mapTriple (C.comp g) b := by
    simp only [mapTriple, q, MinimumTestFamilyAux_fieldChart, RingHom.comp_apply, eval₂Hom_C, g]
  have hV (k : Fin 3) : q (map f (MinimumTestFamilyAux_minimumTestVCoord k)) = C L * X k := by
    rw [fieldChart_map]
    exact testChartWith_VCoord g e y he k
  have h := congrArg q (lineDet_testV_eq f i j hij)
  rw [lineDet_map, hbase, hbase, map_mul, map_mul, hq, hq] at h
  have hv : mapTriple q (mapTriple (map f) minimumTestV) = ⟨C L*X 0, C L*X 1, C L*X 2⟩ := by
    rw [show mapTriple q (mapTriple (map f) minimumTestV) =
      ⟨q (map f (MinimumTestFamilyAux_minimumTestVCoord 0)), q (map f (MinimumTestFamilyAux_minimumTestVCoord 1)),
        q (map f (MinimumTestFamilyAux_minimumTestVCoord 2))⟩ from rfl, hV, hV, hV]
  rw [hv] at h
  have hdet : lineDet (mapTriple (C.comp g) (integralMinimumBasePoint i))
      (mapTriple (C.comp g) (integralMinimumBasePoint j))
      (⟨C L*X 0, C L*X 1, C L*X 2⟩ : Triple (MvPolynomial (Fin 3) F)) =
      C L * minimumCubicFactor g r := by
    rw [minimumCubicFactor, hline]
    simp only [lineDet]
    ring
  rw [hdet, hL, map_mul, map_mul, mul_assoc (C (e i) * C (e j))] at h
  have hne : (C (e i)*C (e j) : MvPolynomial (Fin 3) F) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (he i)) (C_ne_zero.mpr (he j))
  exact (mul_left_cancel₀ hne h).symm

private theorem unsplit_C_e (i : Fin 6) :
    (MinimumTestFamilyAux_testSplit K).symm (C (X (.inl i))) = X (.inl i) := by
  apply (MinimumTestFamilyAux_testSplit K).injective
  rw [RingEquiv.apply_symm_apply]
  change C (X (.inl i)) = sumRingEquiv K _ _ (rename MinimumTestFamilyAux_testSplitVariables (X (.inl i)))
  simp [MinimumTestFamilyAux_testSplitVariables, sumRingEquiv_X_inr]

/-- A prime of the e,y coefficient ring which divides a test row must
divide one of the six e variables. Reduce at the prime and apply the
shifted chart over the fraction field of that quotient. -/
private theorem base_prime_divides_e (hf : Function.Injective f) (r : Fin 11)
    (p : MinimumTestFamilyAux_TestParameterRing K) (hp : Prime p)
    (h : (MinimumTestFamilyAux_testSplit K).symm (C p) ∣ (minimumTestRow f r).1) :
    ∃ i : Fin 6, X (.inl i) ∣ p := by
  classical
  by_contra hn
  let I : Ideal (MinimumTestFamilyAux_TestParameterRing K) := Ideal.span {p}
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let F := FractionRing ((MinimumTestFamilyAux_TestParameterRing K) ⧸ I)
  let emb : MinimumTestFamilyAux_TestParameterRing K →+* F := (algebraMap _ F).comp (Ideal.Quotient.mk I)
  have hzero (a : MinimumTestFamilyAux_TestParameterRing K) : emb a = 0 ↔ p ∣ a := by
    change (algebraMap ((MinimumTestFamilyAux_TestParameterRing K) ⧸ I) F) ((Ideal.Quotient.mk I) a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have he (i : Fin 6) : emb (X (.inl i)) ≠ 0 := by
    intro hz
    have hpX : p ∣ (X (.inl i) : MinimumTestFamilyAux_TestParameterRing K) := (hzero _).mp hz
    have hX : Prime (X (.inl i) : MinimumTestFamilyAux_TestParameterRing K) := X_prime
    have ha : Associated (X (.inl i)) p :=
      (hX.irreducible.dvd_iff.mp hpX).resolve_left hp.not_unit
    exact hn ⟨i, ha.dvd⟩
  have hkill : MinimumTestFamilyAux_fieldChart f emb ((MinimumTestFamilyAux_testSplit K).symm (C p)) = 0 := by
    rw [fieldChart_split f emb]
    simp only [RingHom.comp_apply]
    rw [show (MinimumTestFamilyAux_testSplit K).toRingHom ((MinimumTestFamilyAux_testSplit K).symm (C p)) = C p from
      (MinimumTestFamilyAux_testSplit K).apply_symm_apply _, map_C, (hzero _).mpr (dvd_refl p), map_zero, map_zero]
  have hz := map_dvd (MinimumTestFamilyAux_fieldChart f emb) h
  rw [hkill, zero_dvd_iff] at hz
  have hrow := congrArg Prod.fst (fieldChart_row f emb he r)
  dsimp only at hrow
  rw [hz] at hrow
  have hunit : C ((∏ n : Fin 6, emb (X (.inl n)))^2) ≠ (0 : MvPolynomial (Fin 3) F) :=
    C_ne_zero.mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun n _ => he n))
  have hg : Function.Injective ((emb.comp C).comp f) := (emb.comp C).injective.comp hf
  exact (mul_ne_zero hunit (minimum_cubic_first_ne_zero _ hg r)) hrow.symm

/-- The eleven polynomial gcd candidates of the fifteen-variable test
family, in the order of the manuscript. -/
noncomputable def minimumTestCanonicalGcd (r : Fin 11) : MvPolynomial TestVariable K :=
  match (minimumGcdRow r).linePair with
  | some (i,j) => minimumLinePolynomial (f QuadraticAlgebra.omega) i j
  | none => match (minimumGcdRow r).doublePoint with
    | some i => X (.inl i)
    | none => 1

private theorem canonicalGcd_dvd (hf : Function.Injective f) (r : Fin 11) :
    minimumTestCanonicalGcd f r ∣ (minimumTestRow f r).1 ∧
    minimumTestCanonicalGcd f r ∣ (minimumTestRow f r).2 := by
  cases hline : (minimumGcdRow r).linePair with
  | some ij =>
    obtain ⟨i,j⟩ := ij
    simpa only [minimumTestCanonicalGcd, hline] using minimum_test_line_dvd f hf r i j hline
  | none =>
    cases hd : (minimumGcdRow r).doublePoint with
    | none => simp [minimumTestCanonicalGcd, hline, hd]
    | some i =>
      simpa only [minimumTestCanonicalGcd, hline, hd] using
        (minimum_test_exceptional_exact_over f hf r i).1.mpr hd

private theorem fieldChart_canonical_associated {F : Type*} [Field F]
    (emb : MinimumTestFamilyAux_TestParameterRing K →+* F) (he : ∀ n : Fin 6, emb (X (.inl n)) ≠ 0) (r : Fin 11) :
    Associated (MinimumTestFamilyAux_fieldChart f emb (minimumTestCanonicalGcd f r)) (minimumCubicFactor ((emb.comp C).comp f) r) := by
  cases hline : (minimumGcdRow r).linePair with
  | some ij =>
    obtain ⟨i,j⟩ := ij
    rw [minimumTestCanonicalGcd, hline, fieldChart_line f emb he r i j hline]
    have hu : IsUnit (C (∏ n ∈ (Finset.univ.erase i).erase j, emb (X (.inl n))) :
        MvPolynomial (Fin 3) F) :=
      (Finset.prod_ne_zero_iff.mpr fun n _ => he n).isUnit.map C
    exact associated_of_dvd_dvd (hu.mul_left_dvd.mpr (dvd_refl _)) (dvd_mul_left _ _)
  | none =>
    rw [minimumCubicFactor, hline, minimumTestCanonicalGcd, hline, associated_one_iff_isUnit]
    cases hd : (minimumGcdRow r).doublePoint with
    | none => simpa only [map_one] using (isUnit_one : IsUnit (1 : MvPolynomial (Fin 3) F))
    | some i =>
      have h : MinimumTestFamilyAux_fieldChart f emb (X (.inl i)) = C (emb (X (.inl i))) := by
        simp only [MinimumTestFamilyAux_fieldChart, eval₂Hom_X']
      rw [h]
      exact (he i).isUnit.map C

private theorem canonicalGcd_at_double (r : Fin 11) (i : Fin 6)
    (hi : (minimumGcdRow r).doublePoint = some i) :
    minimumTestCanonicalGcd f r = X (.inl i) := by
  have h : ∀ (r : Fin 11) (i : Fin 6), (minimumGcdRow r).doublePoint = some i →
      (minimumGcdRow r).linePair = none := by decide
  simp only [minimumTestCanonicalGcd, h r i hi, hi]

/-- In the original fifteen-variable polynomial ring the common divisors
are exactly the divisors of the corresponding table entry. -/
theorem minimum_test_canonical_common_divisors (hf : Function.Injective f) (r : Fin 11)
    (p : MvPolynomial TestVariable K) :
    (p ∣ (minimumTestRow f r).1 ∧ p ∣ (minimumTestRow f r).2) ↔
      p ∣ minimumTestCanonicalGcd f r := by
  classical
  let B := MvPolynomial TestVariable K
  let A := MinimumTestFamilyAux_TestParameterRing K
  let F := FractionRing A
  let emb : A →+* F := algebraMap A F
  let a := MinimumTestFamilyAux_fieldChart f emb
  let g : MinimumTestFamilyAux_E →+* F := (emb.comp C).comp f
  letI : GCDMonoid B := UniqueFactorizationMonoid.toGCDMonoid B
  let q := minimumTestRow f r
  let d := minimumTestCanonicalGcd f r
  let G := gcd q.1 q.2
  obtain ⟨hd₁,hd₂⟩ := canonicalGcd_dvd f hf r
  constructor
  · rintro ⟨hp₁,hp₂⟩
    apply (dvd_gcd hp₁ hp₂).trans
    change G ∣ d
    obtain ⟨u,hu⟩ := dvd_gcd hd₁ hd₂
    change G = d*u at hu
    have he (i : Fin 6) : emb (X (.inl i)) ≠ 0 :=
      (map_ne_zero_iff emb (IsFractionRing.injective A F)).mpr (X_ne_zero _)
    have hg : Function.Injective g := (emb.comp C).injective.comp hf
    let b := minimumCubicPair (g QuadraticAlgebra.omega) r
    let D := minimumCubicFactor g r
    have hchart := fieldChart_row f emb he r
    have h1 : a q.1 = C ((∏ i : Fin 6, emb (X (.inl i)))^2)*b.1 := congrArg Prod.fst hchart
    have h2 : a q.2 = C ((∏ i : Fin 6, emb (X (.inl i)))^2)*b.2 := congrArg Prod.snd hchart
    have hL : IsUnit (C ((∏ i : Fin 6, emb (X (.inl i)))^2) : MvPolynomial (Fin 3) F) :=
      (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => he i)).isUnit.map C
    have hga := map_dvd a (gcd_dvd_left q.1 q.2)
    have hgb := map_dvd a (gcd_dvd_right q.1 q.2)
    rw [h1, hL.dvd_mul_left] at hga
    rw [h2, hL.dvd_mul_left] at hgb
    have hD : a G ∣ D := (minimum_cubic_common_divisors g hg r _).mp ⟨hga,hgb⟩
    have hassoc : Associated (a d) D := fieldChart_canonical_associated f emb he r
    have hGa := hD.trans hassoc.symm.dvd
    have hne : a d ≠ 0 := by
      intro hz
      have hdvd := ((minimum_cubic_common_divisors g hg r D).mpr dvd_rfl).1
      exact minimum_cubic_first_ne_zero g hg r (zero_dvd_iff.mp (hz ▸ hassoc.dvd.trans hdvd))
    have huunit : IsUnit (a u) := by
      rw [hu, map_mul] at hGa
      have hh : a d * a u ∣ a d * 1 := by simpa only [mul_one] using hGa
      exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hne).mp hh)
    obtain ⟨c,_,hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp huunit
    let s := (MinimumTestFamilyAux_testSplit K u).constantCoeff
    have huC : MinimumTestFamilyAux_testSplit K u = C s := fieldChart_constant f emb (IsFractionRing.injective A F) u c hcu
    have hus : u = (MinimumTestFamilyAux_testSplit K).symm (C s) :=
      (RingEquiv.symm_apply_apply (MinimumTestFamilyAux_testSplit K) u).symm.trans (congrArg (MinimumTestFamilyAux_testSplit K).symm huC)
    have hsu : IsUnit s := by
      by_contra hn
      have hs0 : s ≠ 0 := by
        intro hz
        exact not_isUnit_zero ((show a u = 0 by rw [hus, hz, map_zero, map_zero, map_zero]) ▸ huunit)
      obtain ⟨v,hv,hdv⟩ := WfDvdMonoid.exists_irreducible_factor hn hs0
      have huv : (MinimumTestFamilyAux_testSplit K).symm (C v) ∣ u := by
        rw [hus]
        exact map_dvd (MinimumTestFamilyAux_testSplit K).symm.toRingHom (map_dvd C hdv)
      have hfirst : (MinimumTestFamilyAux_testSplit K).symm (C v) ∣ q.1 :=
        huv.trans ((dvd_mul_left u d).trans (hu ▸ gcd_dvd_left q.1 q.2))
      obtain ⟨i,hi⟩ := base_prime_divides_e f hf r v hv.prime hfirst
      have hex : X (.inl i) ∣ u := by
        rw [← unsplit_C_e]
        exact (map_dvd (MinimumTestFamilyAux_testSplit K).symm.toRingHom (map_dvd C hi)).trans huv
      have he₁ : X (.inl i) ∣ q.1 := hex.trans ((dvd_mul_left u d).trans (hu ▸ gcd_dvd_left q.1 q.2))
      have he₂ : X (.inl i) ∣ q.2 := hex.trans ((dvd_mul_left u d).trans (hu ▸ gcd_dvd_right q.1 q.2))
      obtain ⟨hDouble,hNot⟩ := minimum_test_exceptional_exact_over f hf r i
      have hdi : d = X (.inl i) := canonicalGcd_at_double f r i (hDouble.mp ⟨he₁,he₂⟩)
      have hsq : (X (.inl i))^2 ∣ G := by
        rw [hu, hdi, pow_two]
        exact mul_dvd_mul_left _ hex
      exact hNot ⟨hsq.trans (gcd_dvd_left _ _), hsq.trans (gcd_dvd_right _ _)⟩
    have huB : IsUnit u := hus ▸ (hsu.map C).map (MinimumTestFamilyAux_testSplit K).symm.toRingHom
    exact (huB.dvd_mul_right.mp (hu ▸ dvd_refl G))
  · exact fun h => ⟨h.trans hd₁, h.trans hd₂⟩

/-- The primitive-value argument uses the two different exceptional
rows to exclude a common polynomial factor of all four coordinates. -/
theorem minimum_testH_no_common_factor (hf : Function.Injective f) (p : MvPolynomial TestVariable K)
    (hx : p ∣ (minimumTestHOver f).x) (hy : p ∣ (minimumTestHOver f).y)
    (hz : p ∣ (minimumTestHOver f).z) (hw : p ∣ (minimumTestHOver f).w) : IsUnit p := by
  let H := minimumTestHOver f
  have h (i : Fin 4) : p ∣ ![H.x,H.y,H.z,H.w] i := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact hw
  have hrow (r : Fin 11) : p ∣ minimumTestCanonicalGcd f r :=
    (minimum_test_canonical_common_divisors f hf r p).mp
      ⟨dvd_add (h _) (dvd_mul_of_dvd_right (h _) _),
        dvd_add (h _) (dvd_mul_of_dvd_right (h _) _)⟩
  have h3 : p ∣ (X (.inl (3 : Fin 6)) : MvPolynomial TestVariable K) := hrow 1
  have h2 : p ∣ (X (.inl (2 : Fin 6)) : MvPolynomial TestVariable K) := hrow 2
  have hp : Prime (X (.inl (3 : Fin 6)) : MvPolynomial TestVariable K) := X_prime
  exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr (fun hd => (by decide : (3 : Fin 6) ≠ 2)
    (Sum.inl.inj (X_dvd_X.mp hd)))) h3 h2

/-- The correspondence between the row order in §2 and the cotangent
table ordered by exceptional points and then by joining lines in §3. -/
def minimumTestCotangentIndex : Fin 11 → Fin 6 ⊕ Fin 5 :=
  ![.inr 0,.inl 3,.inl 2,.inr 2,.inr 3,.inl 0,.inr 4,.inl 1,.inr 1,.inl 5,.inl 4]

theorem minimumTestCotangentIndex_bijective : Function.Bijective minimumTestCotangentIndex := by decide

theorem minimum_test_canonical_eq_cotangent_table {F : Type*} [Field F] [Algebra K F]
    (includePoly : MvPolynomial TestVariable K →ₐ[K] F) (hinj : Function.Injective includePoly)
    (r : Fin 11) :
    minimumTestCanonicalGcd f r =
      (minimumCotangentTable (f QuadraticAlgebra.omega) includePoly hinj
        (minimumTestCotangentIndex r) : MvPolynomial TestVariable K) := by
  fin_cases r <;> rfl

/-- The six e's, the six y's and the three U's give independent
coordinates in the function field. The shifted chart reduces this
to independence of the original polynomial variables. -/
theorem minimum_shifted_variables_independent :
    let A := MvPolynomial TestVariable K
    let F := FractionRing A
    let inc := IsScalarTower.toAlgHom K A F
    AlgebraicIndependent K (fun i : TestVariable => match i with
      | .inl j => inc (X (.inl j))
      | .inr (.inl j) => inc (X (.inr (.inl j)))
      | .inr (.inr k) => minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc k) := by
  dsimp only
  let A := MvPolynomial TestVariable K
  let F := FractionRing A
  let inc := IsScalarTower.toAlgHom K A F
  let R := MinimumTestFamilyAux_TestParameterRing K
  let Q := FractionRing R
  let j : R →+* Q := algebraMap R Q
  let B := MvPolynomial (Fin 3) Q
  let q := MinimumTestFamilyAux_fieldChart f j
  let b : B →+* FractionRing B := algebraMap B (FractionRing B)
  let eqChart := (map j).comp (MinimumTestFamilyAux_testSplit K).toRingHom
  have hj : Function.Injective j := IsFractionRing.injective R Q
  have heqChart : Function.Injective eqChart := (map_injective j hj).comp (MinimumTestFamilyAux_testSplit K).injective
  let shiftValue := MinimumTestFamilyAux_testChartShift ((j.comp C).comp f)
    (fun n => j (X (.inl n))) (fun n => j (X (.inr n)))
  let shift : B →+* B := eval₂Hom C (fun k => X k-C (shiftValue k))
  let unshift : B →+* B := eval₂Hom C (fun k => X k+C (shiftValue k))
  have shiftC (a : Q) : shift (C a) = C a := eval₂Hom_C _ _ _
  have unshiftC (a : Q) : unshift (C a) = C a := eval₂Hom_C _ _ _
  have shiftX (k : Fin 3) : shift (X k) = X k-C (shiftValue k) := eval₂Hom_X' _ _ _
  have unshiftX (k : Fin 3) : unshift (X k) = X k+C (shiftValue k) := eval₂Hom_X' _ _ _
  have hinv : unshift.comp shift = RingHom.id B := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, shiftC, unshiftC, RingHom.id_apply]
    · intro k
      rw [RingHom.comp_apply, shiftX, map_sub, unshiftX, unshiftC, RingHom.id_apply, add_sub_cancel_right]
  have hq : Function.Injective q := by
    rw [show q = shift.comp eqChart from fieldChart_split f j]
    exact (show Function.LeftInverse unshift shift from DFunLike.congr_fun hinv).injective.comp heqChart
  have hb : Function.Injective b := IsFractionRing.injective B (FractionRing B)
  let emb : A →+* FractionRing B := b.comp q
  have hemb : Function.Injective emb := hb.comp hq
  let ψ : F →+* FractionRing B := IsFractionRing.lift (K := F) hemb
  have heval (p : A) : ψ (inc p) = b (q p) :=
    IsFractionRing.lift_algebraMap hemb p
  let x : TestVariable → F := fun i => match i with
    | .inl l => inc (X (.inl l))
    | .inr (.inl l) => inc (X (.inr (.inl l)))
    | .inr (.inr k) => minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc k
  have hshift (k : Fin 3) : ψ (minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc k) = b (X k) := by
    have hscalar (a : K) : ψ (algebraMap K F a) = b (q (C a)) := heval (C a)
    let c : Q →+* FractionRing B := b.comp C
    have hs : shiftValue k =
        ∑ i : Fin 6, j (C (basePointCoordinate (f QuadraticAlgebra.omega) i k)) *
          j (X (.inr i)) / j (X (.inl i)) := by
      unfold shiftValue MinimumTestFamilyAux_testChartShift
      apply Finset.sum_congr rfl
      intro i _
      rw [RingHom.comp_apply, RingHom.comp_apply, baseCoordinateIntegral_eq f, mul_comm]
    simp only [minimumShiftedCoordinate, map_add, map_sum, map_mul, map_div₀, heval,
      hscalar, q, MinimumTestFamilyAux_fieldChart, eval₂Hom_X', eval₂Hom_C, RingHom.comp_apply, map_sub]
    change b (X k) - c (shiftValue k) +
      ∑ i : Fin 6, c (j (C (basePointCoordinate (f QuadraticAlgebra.omega) i k))) *
        c (j (X (.inr i))) / c (j (X (.inl i))) = b (X k)
    simp only [← map_mul c, ← map_div₀ c, ← map_sum, ← hs, sub_add_cancel]
  have hcomp : ψ.comp (aeval x).toRingHom = b.comp eqChart := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change ψ (aeval x (C a)) = b (map j (sumRingEquiv K _ _ (rename MinimumTestFamilyAux_testSplitVariables (C a))))
      rw [aeval_C, show ψ (algebraMap K F a) = b (q (C a)) from heval (C a)]
      simp [q, MinimumTestFamilyAux_fieldChart]
    · intro i
      change ψ (aeval x (X i)) = b (map j (sumRingEquiv K _ _ (rename MinimumTestFamilyAux_testSplitVariables (X i))))
      rw [aeval_X]
      rcases i with i | (i | k)
      · change ψ (inc (X (.inl i))) = _
        rw [heval]
        simp [q, MinimumTestFamilyAux_fieldChart, MinimumTestFamilyAux_testSplitVariables, sumRingEquiv_X_inr]
      · change ψ (inc (X (.inr (.inl i)))) = _
        rw [heval]
        simp [q, MinimumTestFamilyAux_fieldChart, MinimumTestFamilyAux_testSplitVariables, sumRingEquiv_X_inr]
      · change ψ (minimumShiftedCoordinate (f QuadraticAlgebra.omega) inc k) = _
        rw [hshift]
        simp [MinimumTestFamilyAux_testSplitVariables, sumRingEquiv_X_inl]
  change AlgebraicIndependent K x
  rw [algebraicIndependent_iff_injective_aeval]
  exact Function.Injective.of_comp (f := ψ) (show Function.Injective (ψ.comp (aeval x).toRingHom) from
    hcomp.symm ▸ hb.comp heqChart)

end CoefficientField

section OrdinaryCoordinates

def MinimumTestFamilyAux_conjugateSlot : Equiv.Perm (Fin 6) :=
  ⟨![1,0,3,2,5,4], ![1,0,3,2,5,4], by decide, by decide⟩

def ordinaryRealSlot : Fin 6 → Fin 6 := ![0,0,2,2,4,4]

def ordinaryImaginarySlot : Fin 6 → Fin 6 := ![1,1,3,3,5,5]

def ordinaryPairRoot {R : Type*} [Monoid R] (ω : R) : Fin 6 → R :=
  ![ω,ω^2,ω,ω^2,ω,ω^2]

noncomputable def MinimumTestFamilyAux_ordinaryPair {R σ : Type*} [CommRing R] (ω : R)
    (x : Fin 6 → MvPolynomial σ R) (i : Fin 6) : MvPolynomial σ R :=
  x (ordinaryRealSlot i) + C (ordinaryPairRoot ω i)*x (ordinaryImaginarySlot i)

/-- Replace the adjacent e and y variables by conjugate coordinates in
the basis 1, ω. The Z variables are unchanged. -/
noncomputable def minimumOrdinarySubstitution {R : Type*} [CommRing R] (ω : R) :
    MvPolynomial TestVariable R →+* MvPolynomial TestVariable R :=
  eval₂Hom C fun
    | .inl i => MinimumTestFamilyAux_ordinaryPair ω (fun j => X (.inl j)) i
    | .inr (.inl i) => MinimumTestFamilyAux_ordinaryPair ω (fun j => X (.inr (.inl j))) i
    | .inr (.inr k) => X (.inr (.inr k))

theorem minimumOrdinarySubstitution_e {R : Type*} [CommRing R] (ω : R) (i : Fin 6) :
    minimumOrdinarySubstitution ω (X (.inl i)) =
      X (.inl (ordinaryRealSlot i)) + C (ordinaryPairRoot ω i)*X (.inl (ordinaryImaginarySlot i)) :=
  eval₂Hom_X' _ _ _

theorem minimumOrdinarySubstitution_y {R : Type*} [CommRing R] (ω : R) (i : Fin 6) :
    minimumOrdinarySubstitution ω (X (.inr (.inl i))) =
      X (.inr (.inl (ordinaryRealSlot i))) +
        C (ordinaryPairRoot ω i)*X (.inr (.inl (ordinaryImaginarySlot i))) :=
  eval₂Hom_X' _ _ _

theorem minimumOrdinarySubstitution_z {R : Type*} [CommRing R] (ω : R) (i : Fin 3) :
    minimumOrdinarySubstitution ω (X (.inr (.inr i))) = X (.inr (.inr i)) :=
  eval₂Hom_X' _ _ _

noncomputable abbrev MinimumTestFamilyAux_ordinarySub := minimumOrdinarySubstitution (QuadraticAlgebra.omega : MinimumTestFamilyAux_E)

noncomputable abbrev MinimumTestFamilyAux_coefficientConj := map (σ := TestVariable) (starRingEnd MinimumTestFamilyAux_E)

private theorem ordinaryPair_conjugate (x : Fin 6 → MvPolynomial TestVariable MinimumTestFamilyAux_E)
    (hx : ∀ i, MinimumTestFamilyAux_coefficientConj (x i) = x i) (i : Fin 6) :
    MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinaryPair QuadraticAlgebra.omega x i) =
      MinimumTestFamilyAux_ordinaryPair QuadraticAlgebra.omega x (MinimumTestFamilyAux_conjugateSlot i) := by
  have hreal : ∀ j, ordinaryRealSlot (MinimumTestFamilyAux_conjugateSlot j) = ordinaryRealSlot j := by decide
  have himag : ∀ j, ordinaryImaginarySlot (MinimumTestFamilyAux_conjugateSlot j) = ordinaryImaginarySlot j := by decide
  have hroot : ∀ j, star (ordinaryPairRoot (QuadraticAlgebra.omega : MinimumTestFamilyAux_E) j) =
      ordinaryPairRoot QuadraticAlgebra.omega (MinimumTestFamilyAux_conjugateSlot j) := by decide
  simp only [MinimumTestFamilyAux_ordinaryPair, map_add, map_mul, map_C, hx, starRingEnd_apply, hroot, hreal, himag]

private theorem ordinary_e_conjugate (i : Fin 6) :
    MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (X (.inl i))) = MinimumTestFamilyAux_ordinarySub (X (.inl (MinimumTestFamilyAux_conjugateSlot i))) := by
  simpa only [minimumOrdinarySubstitution, eval₂Hom_X'] using
    ordinaryPair_conjugate (fun j => X (.inl j)) (fun j => map_X _ _) i

private theorem ordinary_y_conjugate (i : Fin 6) :
    MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (X (.inr (.inl i)))) =
      MinimumTestFamilyAux_ordinarySub (X (.inr (.inl (MinimumTestFamilyAux_conjugateSlot i)))) := by
  simpa only [minimumOrdinarySubstitution, eval₂Hom_X'] using
    ordinaryPair_conjugate (fun j => X (.inr (.inl j))) (fun j => map_X _ _) i

private theorem ordinary_z_conjugate (k : Fin 3) :
    MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (X (.inr (.inr k)))) = MinimumTestFamilyAux_ordinarySub (X (.inr (.inr k))) := by
  simp only [minimumOrdinarySubstitution, eval₂Hom_X', map_X]

private theorem ordinary_L_conjugate : MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (minimumTestL MinimumTestFamilyAux_E)) =
    MinimumTestFamilyAux_ordinarySub (minimumTestL MinimumTestFamilyAux_E) := by
  simp only [minimumTestL, map_prod, ordinary_e_conjugate]
  exact Equiv.prod_comp MinimumTestFamilyAux_conjugateSlot (fun j => MinimumTestFamilyAux_ordinarySub (X (.inl j)))

private theorem ordinary_VCoord_conjugate (k : Fin 3) :
    MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord k)) = MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord k) := by
  have hb : ∀ i k, star (MinimumTestFamilyAux_integralBaseCoordinate i k) = MinimumTestFamilyAux_integralBaseCoordinate (MinimumTestFamilyAux_conjugateSlot i) k := by
    decide
  have hc (a : MinimumTestFamilyAux_E) : MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (C a)) = MinimumTestFamilyAux_ordinarySub (C (star a)) := by
    simp only [minimumOrdinarySubstitution, eval₂Hom_C, map_C]
    rfl
  simp only [MinimumTestFamilyAux_minimumTestVCoord, map_add, map_mul, ordinary_L_conjugate, ordinary_z_conjugate,
    map_sum, map_prod, ordinary_e_conjugate, ordinary_y_conjugate, hc, hb]
  apply congrArg₂ (· + ·) rfl
  let term (j : Fin 6) := (∏ l ∈ Finset.univ.erase j, MinimumTestFamilyAux_ordinarySub (X (.inl l))) *
    MinimumTestFamilyAux_ordinarySub (X (.inr (.inl j))) * MinimumTestFamilyAux_ordinarySub (C (MinimumTestFamilyAux_integralBaseCoordinate j k))
  have hterm (j : Fin 6) : (∏ l ∈ Finset.univ.erase j, MinimumTestFamilyAux_ordinarySub (X (.inl (MinimumTestFamilyAux_conjugateSlot l)))) *
      MinimumTestFamilyAux_ordinarySub (X (.inr (.inl (MinimumTestFamilyAux_conjugateSlot j)))) *
        MinimumTestFamilyAux_ordinarySub (C (MinimumTestFamilyAux_integralBaseCoordinate (MinimumTestFamilyAux_conjugateSlot j) k)) = term (MinimumTestFamilyAux_conjugateSlot j) := by
    have he : (Finset.univ.erase j).map MinimumTestFamilyAux_conjugateSlot.toEmbedding =
        Finset.univ.erase (MinimumTestFamilyAux_conjugateSlot j) := by
      rw [Finset.map_erase, Finset.map_univ_equiv]
      rfl
    unfold term
    rw [← he, Finset.prod_map]
    rfl
  simp_rw [hterm]
  exact Equiv.sum_comp MinimumTestFamilyAux_conjugateSlot term

def MinimumTestFamilyAux_ordinaryBaseE : Fin 6 → MinimumTestFamilyAux_E := ![1,0,1,0,1,0]

def MinimumTestFamilyAux_ordinaryBasePoint : TestVariable → MinimumTestFamilyAux_E
  | .inl j => MinimumTestFamilyAux_ordinaryBaseE j
  | .inr (.inl _) => 0
  | .inr (.inr k) => ![1,-1,-1] k

private theorem ordinary_L_ne_zero : MinimumTestFamilyAux_ordinarySub (minimumTestL MinimumTestFamilyAux_E) ≠ 0 := by
  have h (j : Fin 6) : eval MinimumTestFamilyAux_ordinaryBasePoint (MinimumTestFamilyAux_ordinarySub (X (.inl j))) = 1 := by
    fin_cases j <;> simp [minimumOrdinarySubstitution, MinimumTestFamilyAux_ordinaryPair, MinimumTestFamilyAux_ordinaryBasePoint,
      MinimumTestFamilyAux_ordinaryBaseE, ordinaryRealSlot, ordinaryImaginarySlot, map_add, map_mul]
  intro hz
  have he : eval MinimumTestFamilyAux_ordinaryBasePoint (MinimumTestFamilyAux_ordinarySub (minimumTestL MinimumTestFamilyAux_E)) = 1 := by
    simp only [minimumTestL, map_prod, h, Finset.prod_const_one]
  rw [hz, map_zero] at he
  exact zero_ne_one he

set_option maxHeartbeats 3000000 in
/-- Substitution by conjugate pairs makes every coefficient of the test
family fixed by conjugation. -/
theorem minimum_test_ordinary_conjugation :
    (minimumTestH.map MinimumTestFamilyAux_ordinarySub).map MinimumTestFamilyAux_coefficientConj = minimumTestH.map MinimumTestFamilyAux_ordinarySub := by
  let H := minimumTestH.map MinimumTestFamilyAux_ordinarySub
  let V := mapTriple MinimumTestFamilyAux_ordinarySub minimumTestV
  let L := MinimumTestFamilyAux_ordinarySub (minimumTestL MinimumTestFamilyAux_E)
  have h : H.scale L = cubic V := by
    have he := congrArg (Quadruple.map MinimumTestFamilyAux_ordinarySub) minimumTestH_mul_L
    rw [test_scale_map, test_cubic_map] at he
    exact he
  have hv : mapTriple MinimumTestFamilyAux_coefficientConj V = V := by
    change (⟨MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord 0)),
      MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord 1)),
      MinimumTestFamilyAux_coefficientConj (MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord 2))⟩ : Triple (MvPolynomial TestVariable MinimumTestFamilyAux_E)) =
      ⟨MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord 0), MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord 1),
        MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord 2)⟩
    simp only [ordinary_VCoord_conjugate]
  have hs := congrArg (Quadruple.map MinimumTestFamilyAux_coefficientConj) h
  rw [test_scale_map, test_cubic_map] at hs
  change (H.map MinimumTestFamilyAux_coefficientConj).scale (MinimumTestFamilyAux_coefficientConj L) = cubic (mapTriple MinimumTestFamilyAux_coefficientConj V) at hs
  rw [hv, show MinimumTestFamilyAux_coefficientConj L = L from ordinary_L_conjugate, ← h] at hs
  exact test_scale_cancel ordinary_L_ne_zero hs

noncomputable def MinimumTestFamilyAux_integralCoefficients (p : MvPolynomial TestVariable MinimumTestFamilyAux_E) :
    MvPolynomial TestVariable ℤ :=
  ∑ n ∈ p.support, monomial n (p.coeff n).re

private theorem map_integralCoefficients (p : MvPolynomial TestVariable MinimumTestFamilyAux_E) (h : MinimumTestFamilyAux_coefficientConj p = p) :
    map (Int.castRingHom MinimumTestFamilyAux_E) (MinimumTestFamilyAux_integralCoefficients p) = p := by
  have hcoeff (n : TestVariable →₀ ℕ) : ((p.coeff n).re : MinimumTestFamilyAux_E) = p.coeff n := by
    have hs := congrArg (fun q : MvPolynomial TestVariable MinimumTestFamilyAux_E => q.coeff n) h
    simp only [coeff_map, starRingEnd_apply] at hs
    have hi := congrArg QuadraticAlgebra.im hs
    rw [QuadraticAlgebra.im_star] at hi
    have hz : (p.coeff n).im = 0 := by omega
    exact QuadraticAlgebra.ext (by simp) (by simpa using hz.symm)
  unfold MinimumTestFamilyAux_integralCoefficients
  simp only [map_sum, map_monomial]
  change (∑ n ∈ p.support, monomial n (((p.coeff n).re : ℤ) : MinimumTestFamilyAux_E)) = _
  simp only [hcoeff]
  exact p.as_sum.symm

/-- The common denominator of the shifted coordinates in ordinary variables. -/
noncomputable def minimumTestLOrdinary : MvPolynomial TestVariable ℤ :=
  MinimumTestFamilyAux_integralCoefficients (MinimumTestFamilyAux_ordinarySub (minimumTestL MinimumTestFamilyAux_E))

/-- The three integral numerators of the shifted coordinates in ordinary variables. -/
noncomputable def minimumTestVOrdinary (k : Fin 3) : MvPolynomial TestVariable ℤ :=
  MinimumTestFamilyAux_integralCoefficients (MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord k))

theorem minimum_test_ordinary_L_coefficients :
    map (Int.castRingHom MinimumTestFamilyAux_E) minimumTestLOrdinary = MinimumTestFamilyAux_ordinarySub (minimumTestL MinimumTestFamilyAux_E) :=
  map_integralCoefficients _ ordinary_L_conjugate

theorem minimum_test_ordinary_L_ne_zero : minimumTestLOrdinary ≠ 0 := by
  intro h
  exact ordinary_L_ne_zero (minimum_test_ordinary_L_coefficients.symm.trans (h ▸ map_zero _))

private theorem minimum_test_ordinary_V_coefficients (k : Fin 3) :
    map (Int.castRingHom MinimumTestFamilyAux_E) (minimumTestVOrdinary k) = MinimumTestFamilyAux_ordinarySub (MinimumTestFamilyAux_minimumTestVCoord k) :=
  map_integralCoefficients _ (ordinary_VCoord_conjugate k)

/-- The test family in the fifteen ordinary integer variables from §2. -/
noncomputable def minimumTestHOrdinary : Quadruple (MvPolynomial TestVariable ℤ) :=
  (minimumTestH.map MinimumTestFamilyAux_ordinarySub).map MinimumTestFamilyAux_integralCoefficients

theorem minimum_test_ordinary_coefficients :
    minimumTestHOrdinary.map (map (Int.castRingHom MinimumTestFamilyAux_E)) = minimumTestH.map MinimumTestFamilyAux_ordinarySub := by
  let q := minimumTestH.map MinimumTestFamilyAux_ordinarySub
  have h : q.map MinimumTestFamilyAux_coefficientConj = q := minimum_test_ordinary_conjugation
  apply Quadruple.ext
  · exact map_integralCoefficients q.x (congrArg Quadruple.x h)
  · exact map_integralCoefficients q.y (congrArg Quadruple.y h)
  · exact map_integralCoefficients q.z (congrArg Quadruple.z h)
  · exact map_integralCoefficients q.w (congrArg Quadruple.w h)

theorem minimum_test_ordinary_cubeSum : minimumTestHOrdinary.cubeSum = 0 := by
  apply (map_injective (Int.castRingHom MinimumTestFamilyAux_E) (Int.cast_injective (α := MinimumTestFamilyAux_E)))
  rw [← Quadruple.cubeSum_map, minimum_test_ordinary_coefficients, Quadruple.cubeSum_map,
    minimumTestH_cubeSum, map_zero, map_zero]

/-- The Eisenstein test input associated to an ordinary integer input. -/
noncomputable def minimumOrdinaryTestInput (s : TestVariable → ℤ) (i : TestVariable) : MinimumTestFamilyAux_E :=
  eval (fun k => (s k : MinimumTestFamilyAux_E)) (MinimumTestFamilyAux_ordinarySub (X i))

theorem minimum_ordinary_eval_substitution (s : TestVariable → ℤ) (p : MvPolynomial TestVariable MinimumTestFamilyAux_E) :
    eval (fun k => (s k : MinimumTestFamilyAux_E)) (MinimumTestFamilyAux_ordinarySub p) = eval (minimumOrdinaryTestInput s) p := by
  have h : (eval (fun k => (s k : MinimumTestFamilyAux_E))).comp MinimumTestFamilyAux_ordinarySub = eval (minimumOrdinaryTestInput s) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, minimumOrdinarySubstitution, eval₂Hom_C, eval_C]
    · intro i
      simp only [RingHom.comp_apply, eval_X, minimumOrdinaryTestInput]
  exact DFunLike.congr_fun h p

/-- Evaluation of the ordinary integral polynomials agrees with the
Eisenstein test family at the prescribed conjugate inputs. -/
theorem minimum_test_ordinary_eval (s : TestVariable → ℤ) :
    (minimumTestHOrdinary.map (eval s)).map (Int.castRingHom MinimumTestFamilyAux_E) =
      minimumTestH.map (eval (minimumOrdinaryTestInput s)) := by
  have he (p : MvPolynomial TestVariable ℤ) :
      (Int.castRingHom MinimumTestFamilyAux_E) (eval s p) = eval (fun k => (s k : MinimumTestFamilyAux_E)) (map (Int.castRingHom MinimumTestFamilyAux_E) p) :=
    (eval₂_comp (Int.castRingHom MinimumTestFamilyAux_E) s p).trans (eval_map (Int.castRingHom MinimumTestFamilyAux_E) _ _).symm
  have hf := congrArg (Quadruple.map (eval (fun k => (s k : MinimumTestFamilyAux_E)))) minimum_test_ordinary_coefficients
  simp only [Quadruple.map, minimum_ordinary_eval_substitution] at hf
  apply Quadruple.ext
  · simpa only [Quadruple.map, he] using congrArg Quadruple.x hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.y hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.z hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.w hf

/-- The ordinary integer point corresponding to eᵢ = 1, yᵢ = 0
and Z = (1, -1, -1). -/
def minimumOrdinaryBaseInput : TestVariable → ℤ
  | .inl i => (![1,0,1,0,1,0] : Fin 6 → ℤ) i
  | .inr (.inl _) => 0
  | .inr (.inr i) => (![1,-1,-1] : Fin 3 → ℤ) i

theorem minimum_ordinary_base_input :
    minimumOrdinaryTestInput minimumOrdinaryBaseInput = minimumTestBaseInput := by
  funext i
  rcases i with i | (i | k)
  · fin_cases i <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution, MinimumTestFamilyAux_ordinaryPair,
      minimumOrdinaryBaseInput, minimumTestBaseInput, ordinaryRealSlot, ordinaryImaginarySlot]
  · fin_cases i <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution, MinimumTestFamilyAux_ordinaryPair,
      minimumOrdinaryBaseInput, minimumTestBaseInput, ordinaryRealSlot, ordinaryImaginarySlot]
  · fin_cases k <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution,
      minimumOrdinaryBaseInput, minimumTestBaseInput]

theorem minimum_test_ordinary_base_value :
    minimumTestHOrdinary.map (eval minimumOrdinaryBaseInput) = ⟨3,-6,5,4⟩ := by
  have h := minimum_test_ordinary_eval minimumOrdinaryBaseInput
  rw [minimum_ordinary_base_input, minimumTestH_base_value] at h
  apply Quadruple.ext
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.x h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat] using congrArg Quadruple.y h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.z h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.w h)

noncomputable def MinimumTestFamilyAux_ordinaryPairInverse {K σ : Type*} [Field K] (ω : K)
    (x : Fin 6 → MvPolynomial σ K) (i : Fin 6) : MvPolynomial σ K :=
  if i.val % 2 = 0 then
    C (ω-ω^2)⁻¹ * (C ω * x (ordinaryImaginarySlot i) - C (ω^2) * x (ordinaryRealSlot i))
  else C (ω-ω^2)⁻¹ * (x (ordinaryRealSlot i) - x (ordinaryImaginarySlot i))

noncomputable def MinimumTestFamilyAux_ordinarySubstitutionInverse {K : Type*} [Field K] (ω : K) :
    MvPolynomial TestVariable K →+* MvPolynomial TestVariable K :=
  eval₂Hom C fun
    | .inl i => MinimumTestFamilyAux_ordinaryPairInverse ω (fun j => X (.inl j)) i
    | .inr (.inl i) => MinimumTestFamilyAux_ordinaryPairInverse ω (fun j => X (.inr (.inl j))) i
    | .inr (.inr k) => X (.inr (.inr k))

set_option maxHeartbeats 5000000 in
/-- The ordinary coordinate change is invertible over a field containing
two distinct conjugate roots. -/
noncomputable def minimumOrdinarySubstitutionEquiv {K : Type*} [Field K] (ω : K)
    (hω : ω ≠ ω^2) : MvPolynomial TestVariable K ≃+* MvPolynomial TestVariable K := by
  let B := MvPolynomial TestVariable K
  let forward := minimumOrdinarySubstitution ω
  let inverse := MinimumTestFamilyAux_ordinarySubstitutionInverse ω
  let d : B := C (ω-ω^2)⁻¹
  let a : B := C ω
  let b : B := C (ω^2)
  have he : d*(a-b) = 1 := by
    simp only [d, a, b, ← map_sub C, ← map_mul C, inv_mul_cancel₀ (sub_ne_zero.mpr hω), map_one]
  have l₁ (u v : B) : d*(a*(u+b*v)-b*(u+a*v)) = u := by linear_combination u*he
  have l₂ (u v : B) : d*((u+a*v)-(u+b*v)) = v := by linear_combination v*he
  have r₁ (u v : B) : d*(a*v-b*u)+a*(d*(u-v)) = u := by linear_combination u*he
  have r₂ (u v : B) : d*(a*v-b*u)+b*(d*(u-v)) = v := by linear_combination v*he
  have forwardC (z : K) : forward (C z) = C z :=
    eval₂Hom_C _ _ _
  have inverseC (z : K) : inverse (C z) = C z :=
    eval₂Hom_C _ _ _
  have inverseE (i : Fin 6) : inverse (X (.inl i)) =
      MinimumTestFamilyAux_ordinaryPairInverse ω (fun j => X (.inl j)) i :=
    eval₂Hom_X' _ _ _
  have inverseY (i : Fin 6) : inverse (X (.inr (.inl i))) =
      MinimumTestFamilyAux_ordinaryPairInverse ω (fun j => X (.inr (.inl j))) i :=
    eval₂Hom_X' _ _ _
  have inverseZ (i : Fin 3) : inverse (X (.inr (.inr i))) = X (.inr (.inr i)) :=
    eval₂Hom_X' _ _ _
  have forwardPairInverse (x : Fin 6 → B) (i : Fin 6) :
      forward (MinimumTestFamilyAux_ordinaryPairInverse ω x i) = MinimumTestFamilyAux_ordinaryPairInverse ω (forward ∘ x) i := by
    unfold MinimumTestFamilyAux_ordinaryPairInverse
    split <;> simp only [map_sub, map_mul, forwardC, Function.comp_apply]
  have inversePair (x : Fin 6 → B) (i : Fin 6) :
      inverse (MinimumTestFamilyAux_ordinaryPair ω x i) = MinimumTestFamilyAux_ordinaryPair ω (inverse ∘ x) i := by
    simp only [MinimumTestFamilyAux_ordinaryPair, map_add, map_mul, inverseC, Function.comp_apply]
  have undoForward (x : Fin 6 → B) (i : Fin 6) :
      MinimumTestFamilyAux_ordinaryPairInverse ω (MinimumTestFamilyAux_ordinaryPair ω x) i = x i := by
    fin_cases i
    · exact l₁ (x 0) (x 1)
    · exact l₂ (x 0) (x 1)
    · exact l₁ (x 2) (x 3)
    · exact l₂ (x 2) (x 3)
    · exact l₁ (x 4) (x 5)
    · exact l₂ (x 4) (x 5)
  have undoInverse (x : Fin 6 → B) (i : Fin 6) :
      MinimumTestFamilyAux_ordinaryPair ω (MinimumTestFamilyAux_ordinaryPairInverse ω x) i = x i := by
    fin_cases i
    · exact r₁ (x 0) (x 1)
    · exact r₂ (x 0) (x 1)
    · exact r₁ (x 2) (x 3)
    · exact r₂ (x 2) (x 3)
    · exact r₁ (x 4) (x 5)
    · exact r₂ (x 4) (x 5)
  have forwardE (i : Fin 6) : forward (X (.inl i)) =
      MinimumTestFamilyAux_ordinaryPair ω (fun j => X (.inl j)) i :=
    eval₂Hom_X' _ _ _
  have forwardY (i : Fin 6) : forward (X (.inr (.inl i))) =
      MinimumTestFamilyAux_ordinaryPair ω (fun j => X (.inr (.inl j))) i :=
    eval₂Hom_X' _ _ _
  have forwardZ (i : Fin 3) : forward (X (.inr (.inr i))) = X (.inr (.inr i)) :=
    minimumOrdinarySubstitution_z ω i
  have rightInv : forward.comp inverse = RingHom.id B := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, RingHom.id_apply, inverseC, forwardC]
    · intro v
      change forward (inverse (X v)) = X v
      rcases v with i | (i | i)
      · simp only [inverseE, forwardPairInverse, Function.comp_def, forwardE]
        exact undoForward (fun j => X (.inl j)) i
      · simp only [inverseY, forwardPairInverse, Function.comp_def, forwardY]
        exact undoForward (fun j => X (.inr (.inl j))) i
      · rw [inverseZ, forwardZ]
  have leftInv : inverse.comp forward = RingHom.id B := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, RingHom.id_apply, forwardC, inverseC]
    · intro v
      change inverse (forward (X v)) = X v
      rcases v with i | (i | i)
      · simp only [forwardE, inversePair, Function.comp_def, inverseE]
        exact undoInverse (fun j => X (.inl j)) i
      · simp only [forwardY, inversePair, Function.comp_def, inverseY]
        exact undoInverse (fun j => X (.inr (.inl j))) i
      · rw [forwardZ, inverseZ]
  exact RingEquiv.ofRingHom forward inverse rightInv leftInv

theorem minimumOrdinarySubstitution_map_ring {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (ω : R) :
    (map f).comp (minimumOrdinarySubstitution ω) =
      (minimumOrdinarySubstitution (f ω)).comp (map f) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [minimumOrdinarySubstitution]
  · rintro (i | (i | k))
    · fin_cases i <;> simp [minimumOrdinarySubstitution, MinimumTestFamilyAux_ordinaryPair, ordinaryPairRoot,
        ordinaryRealSlot, ordinaryImaginarySlot, map_pow]
    · fin_cases i <;> simp [minimumOrdinarySubstitution, MinimumTestFamilyAux_ordinaryPair, ordinaryPairRoot,
        ordinaryRealSlot, ordinaryImaginarySlot, map_pow]
    · simp [minimumOrdinarySubstitution]

theorem minimumOrdinarySubstitution_map {K : Type*} [Field K] (f : MinimumTestFamilyAux_E →+* K) :
    (map f).comp MinimumTestFamilyAux_ordinarySub =
      (minimumOrdinarySubstitution (f QuadraticAlgebra.omega)).comp (map f) :=
  minimumOrdinarySubstitution_map_ring f QuadraticAlgebra.omega

private theorem int_map_ordinary_coefficients {K : Type*} [Field K] (f : MinimumTestFamilyAux_E →+* K)
    (P : MvPolynomial TestVariable MinimumTestFamilyAux_E) (Q : MvPolynomial TestVariable ℤ)
    (hQ : map (Int.castRingHom MinimumTestFamilyAux_E) Q = MinimumTestFamilyAux_ordinarySub P) :
    map (Int.castRingHom K) Q =
      minimumOrdinarySubstitution (f QuadraticAlgebra.omega) (map f P) := by
  have hcast : f.comp (Int.castRingHom MinimumTestFamilyAux_E) = Int.castRingHom K := by
    ext i
    exact map_intCast f i
  rw [← hcast, ← MvPolynomial.map_map, hQ]
  exact DFunLike.congr_fun (minimumOrdinarySubstitution_map f) P

theorem minimum_test_ordinary_L_over {K : Type*} [Field K] (f : MinimumTestFamilyAux_E →+* K) :
    map (Int.castRingHom K) minimumTestLOrdinary =
      minimumOrdinarySubstitution (f QuadraticAlgebra.omega) (minimumTestL K) := by
  rw [int_map_ordinary_coefficients f _ _ minimum_test_ordinary_L_coefficients]
  simp only [minimumTestL, map_prod, map_X]

theorem minimum_test_ordinary_V_over {K : Type*} [Field K] (f : MinimumTestFamilyAux_E →+* K) (k : Fin 3) :
    map (Int.castRingHom K) (minimumTestVOrdinary k) =
      minimumOrdinarySubstitution (f QuadraticAlgebra.omega)
        (minimumShiftedNumerator (f QuadraticAlgebra.omega) k) := by
  rw [int_map_ordinary_coefficients f _ _ (minimum_test_ordinary_V_coefficients k)]
  congr 1
  simp only [MinimumTestFamilyAux_minimumTestVCoord, minimumShiftedNumerator, minimumTestL, map_add, map_mul,
    map_sum, map_prod, map_X, map_C, baseCoordinateIntegral_eq f]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem minimum_test_ordinary_over {K : Type*} [Field K] (f : MinimumTestFamilyAux_E →+* K) :
    minimumTestHOrdinary.map (map (Int.castRingHom K)) =
      (minimumTestHOver f).map (minimumOrdinarySubstitution (f QuadraticAlgebra.omega)) := by
  have hc : f.comp (Int.castRingHom MinimumTestFamilyAux_E) = Int.castRingHom K := by
    ext z
    exact map_intCast f z
  have he := congrArg (Quadruple.map (map f)) minimum_test_ordinary_coefficients
  have hp (p : MvPolynomial TestVariable MinimumTestFamilyAux_E) :
      map f (MinimumTestFamilyAux_ordinarySub p) = minimumOrdinarySubstitution (f QuadraticAlgebra.omega) (map f p) :=
    DFunLike.congr_fun (minimumOrdinarySubstitution_map f) p
  apply Quadruple.ext
  · simpa only [Quadruple.map, minimumTestHOver, MvPolynomial.map_map, hc, hp] using congrArg Quadruple.x he
  · simpa only [Quadruple.map, minimumTestHOver, MvPolynomial.map_map, hc, hp] using congrArg Quadruple.y he
  · simpa only [Quadruple.map, minimumTestHOver, MvPolynomial.map_map, hc, hp] using congrArg Quadruple.z he
  · simpa only [Quadruple.map, minimumTestHOver, MvPolynomial.map_map, hc, hp] using congrArg Quadruple.w he

/-- The four integral test polynomials in the ordinary coordinates have
no common nonconstant divisor after extending to the Eisenstein field. -/
theorem minimum_test_ordinary_no_common_factor {K : Type*} [Field K]
    (f : MinimumTestFamilyAux_E →+* K) (hf : Function.Injective f) (p : MvPolynomial TestVariable K)
    (hx : p ∣ map (Int.castRingHom K) minimumTestHOrdinary.x)
    (hy : p ∣ map (Int.castRingHom K) minimumTestHOrdinary.y)
    (hz : p ∣ map (Int.castRingHom K) minimumTestHOrdinary.z)
    (hw : p ∣ map (Int.castRingHom K) minimumTestHOrdinary.w) :
    IsUnit p := by
  let ω := f QuadraticAlgebra.omega
  have hω : ω ≠ ω^2 := by
    simpa only [ω, map_pow] using hf.ne
      (show (QuadraticAlgebra.omega : MinimumTestFamilyAux_E) ≠ QuadraticAlgebra.omega^2 by decide)
  let σ := minimumOrdinarySubstitutionEquiv ω hω
  have h (proj : Quadruple (MvPolynomial TestVariable K) → MvPolynomial TestVariable K) :=
    congrArg proj (minimum_test_ordinary_over f)
  have unshift (a b : MvPolynomial TestVariable K) (he : a = σ b) (hd : p ∣ a) :
      σ.symm p ∣ b := by
    have hd' : σ.symm p ∣ σ.symm a := map_dvd σ.symm.toRingHom hd
    rwa [he, RingEquiv.symm_apply_apply] at hd'
  have hu := minimum_testH_no_common_factor f hf (σ.symm p)
    (unshift _ _ (h Quadruple.x) hx) (unshift _ _ (h Quadruple.y) hy)
    (unshift _ _ (h Quadruple.z) hz) (unshift _ _ (h Quadruple.w) hw)
  have hu' : IsUnit (σ (σ.symm p)) := hu.map σ.toRingHom
  rwa [RingEquiv.apply_symm_apply] at hu'

end OrdinaryCoordinates

end FourCubes.Minimum

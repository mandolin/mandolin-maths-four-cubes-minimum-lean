module

public import FourCubes.MinimumCotangent
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

/-- The e and y variables are kept separate from the three Z variables. -/
abbrev TestVariable := Fin 6 ⊕ (Fin 6 ⊕ Fin 3)

/-- The common-denominator numerator of a linear form evaluated at U.
The coefficients bCoeff are the values of the form on the six base points. -/
noncomputable def linearNumerator {K : Type*} [Field K]
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K) : MvPolynomial TestVariable K :=
  (∏ j : Fin 6, X (.inl j)) * (∑ k : Fin 3, C (zCoeff k) * X (.inr (.inr k))) +
    ∑ j : Fin 6, (∏ k ∈ Finset.univ.erase j, X (.inl k)) *
      (C (bCoeff j) * X (.inr (.inl j)))

/-- A missing e-slot forces the corresponding linear coefficient to vanish.
Evaluate the cleared numerator at eᵢ=0, all other e's equal to one,
yᵢ=1, and all Z's equal to zero. -/
theorem missing_slot_forces_vanishing {K : Type*} [Field K]
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K)
    (weight : Fin 6 → ℕ) (i : Fin 6) (hi : weight i = 0)
    (hregular : (X (.inl i) : MvPolynomial TestVariable K) ∣
      (∏ j : Fin 6, X (.inl j) ^ weight j) * linearNumerator zCoeff bCoeff) :
    bCoeff i = 0 := by
  let point : TestVariable → K := Sum.elim
    (fun j => if j = i then 0 else 1)
    (Sum.elim (fun j => if j = i then 1 else 0) (fun _ => 0))
  have hp : eval point (X (.inl i) : MvPolynomial TestVariable K) = 0 := by
    simp [point]
  have hw : eval point (∏ j : Fin 6, (X (.inl j) : MvPolynomial TestVariable K) ^ weight j) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = i
    · subst j
      simp [point, hi]
    · simp [point, hj]
  have hnum : eval point (linearNumerator zCoeff bCoeff) = bCoeff i := by
    rw [linearNumerator, map_add, map_mul, map_sum, map_sum]
    simp only [map_mul, eval_C, eval_X]
    have hz : (∑ k : Fin 3, zCoeff k * point (.inr (.inr k))) = 0 := by simp [point]
    rw [hz, mul_zero, zero_add, Finset.sum_eq_single i]
    · rw [map_prod]
      have he : (∏ k ∈ Finset.univ.erase i, eval point (X (.inl k))) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        simp [point, (Finset.mem_erase.mp hk).1]
      simp [point]
    · intro j _ hj
      simp [point, hj]
    · simp
  obtain ⟨q, hq⟩ := hregular
  have h := congrArg (eval point) hq
  simpa only [map_mul, hw, hnum, hp, one_mul, zero_mul] using h


/-- Apply the missing-slot test to a homogeneous linear expression in the
fraction field that also comes from the original polynomial ring. -/
theorem linear_intersection_missing_slot {K F : Type*} [Field K] [Field F]
    (includePoly : MvPolynomial TestVariable K →+* F)
    (hinj : Function.Injective includePoly)
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K)
    (weight : Fin 6 → ℕ) (i : Fin 6) (hi : weight i = 0)
    (regular : MvPolynomial TestVariable K)
    (hregular : includePoly regular =
      includePoly ((∏ j : Fin 6, X (.inl j) ^ weight j) * linearNumerator zCoeff bCoeff) /
        includePoly (∏ j : Fin 6, X (.inl j))) :
    bCoeff i = 0 := by
  let denominator : MvPolynomial TestVariable K := ∏ j : Fin 6, X (.inl j)
  have hnonzero : includePoly denominator ≠ 0 := by
    apply (map_ne_zero_iff includePoly hinj).mpr
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)
  have hcross : regular * denominator =
      (∏ j : Fin 6, X (.inl j) ^ weight j) * linearNumerator zCoeff bCoeff := by
    apply hinj
    rw [map_mul]
    exact (eq_div_iff hnonzero).mp hregular
  apply missing_slot_forces_vanishing zCoeff bCoeff weight i hi
  rw [← hcross]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
    (fun j : Fin 6 => (X (.inl j) : MvPolynomial TestVariable K)) (Finset.mem_univ i)) _


/-- A polynomial U-linear factor of the line degree vanishes on three
distinct base-point slots after the positive constant factor is removed. -/
theorem line_intersection_three_zeroes {K F : Type*} [Field K] [Field F]
    (includePoly : MvPolynomial TestVariable K →+* F)
    (hinj : Function.Injective includePoly)
    (zCoeff : Fin 3 → K) (bCoeff : Fin 6 → K)
    {i j : Fin 6} (constantWeight linearWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + linearWeight k =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k)
    (regular : MvPolynomial TestVariable K)
    (hregular : includePoly regular =
      includePoly ((∏ k : Fin 6, X (.inl k) ^ linearWeight k) * linearNumerator zCoeff bCoeff) /
        includePoly (∏ k : Fin 6, X (.inl k))) :
    bCoeff i = 0 ∧ bCoeff j = 0 ∧
      ∃ k, k ≠ i ∧ k ≠ j ∧ bCoeff k = 0 := by
  obtain ⟨hi, hj, k, hki, hkj, hk⟩ :=
    line_degree_loses_third_slot constantWeight linearWeight hweight hpositive
  have vanish (l : Fin 6) (hl : linearWeight l = 0) : bCoeff l = 0 :=
    linear_intersection_missing_slot includePoly hinj zCoeff bCoeff linearWeight l hl regular hregular
  exact ⟨vanish i hi, vanish j hj, k, hki, hkj, vanish k hk⟩


/-- Over the coefficient field the three vanishing values give a homogeneous
three-by-three system. The nonzero determinant forces the form to be zero. -/
theorem linear_form_zero_of_three_values {K : Type*} [Field K]
    (a b c d e f g h l x y z : K)
    (hdet : a * (e*l-f*h) - b * (d*l-f*g) + c * (d*h-e*g) ≠ 0)
    (h₁ : a*x+b*y+c*z = 0)
    (h₂ : d*x+e*y+f*z = 0)
    (h₃ : g*x+h*y+l*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hdet,
    (mul_eq_zero.mp ?_).resolve_left hdet,
    (mul_eq_zero.mp ?_).resolve_left hdet⟩
  · linear_combination (e*l-f*h)*h₁ + (c*h-b*l)*h₂ + (b*f-c*e)*h₃
  · linear_combination (f*g-d*l)*h₁ + (a*l-c*g)*h₂ + (c*d-a*f)*h₃
  · linear_combination (d*h-e*g)*h₁ + (b*g-a*h)*h₂ + (a*e-b*d)*h₃


/-- Evaluate the integral Eisenstein coordinates in the coefficient field. -/
def eisensteinValue {K : Type*} [Field K] (ω : K) (v : Eisenstein ℤ) : K :=
  (v.re : K) + (v.im : K) * ω

private theorem eisensteinValue_mul {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (a b : Eisenstein ℤ) :
    eisensteinValue ω (a*b) = eisensteinValue ω a * eisensteinValue ω b := by
  simp only [eisensteinValue, Eisenstein.mul_re, Eisenstein.mul_im, Int.cast_sub,
    Int.cast_add, Int.cast_mul]
  linear_combination -(a.im : K) * (b.im : K) * hω

private theorem eisensteinValue_sub {K : Type*} [Field K] (ω : K) (a b : Eisenstein ℤ) :
    eisensteinValue ω (a-b) = eisensteinValue ω a - eisensteinValue ω b := by
  simp only [eisensteinValue, Eisenstein.sub_re, Eisenstein.sub_im, Int.cast_sub]
  ring

private theorem eisensteinValue_add {K : Type*} [Field K] (ω : K) (a b : Eisenstein ℤ) :
    eisensteinValue ω (a+b) = eisensteinValue ω a + eisensteinValue ω b := by
  simp only [eisensteinValue, Eisenstein.add_re, Eisenstein.add_im, Int.cast_add]
  ring

def minimumBasePointValue {K : Type*} [Field K] (ω : K) (i : Fin 6) : Triple K :=
  let p := minimumBasePoint i
  ⟨eisensteinValue ω p.a, eisensteinValue ω p.b, eisensteinValue ω p.c⟩

def minimumBaseLinearValue {K : Type*} [Field K] (ω : K)
    (zCoeff : Fin 3 → K) (i : Fin 6) : K :=
  let p := minimumBasePointValue ω i
  p.a * zCoeff 0 + p.b * zCoeff 1 + p.c * zCoeff 2

/-- The computed Eisenstein determinant remains nonzero in a coefficient
field equipped with the independent basis 1, ω. -/
theorem minimum_linear_form_zero {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (zCoeff : Fin 3 → K) (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : minimumBaseLinearValue ω zCoeff i = 0) (hj : minimumBaseLinearValue ω zCoeff j = 0)
    (hk : minimumBaseLinearValue ω zCoeff k = 0) : zCoeff = 0 := by
  let u := minimumBasePointValue ω i
  let v := minimumBasePointValue ω j
  let w := minimumBasePointValue ω k
  have hdet : eisensteinValue ω (minimumBaseDet i j k) ≠ 0 := by
    intro hz
    have hE : minimumBaseDet i j k = (⟨0, 0⟩ : Eisenstein ℤ) :=
      hbasis (hz.trans (by simp [eisensteinValue]))
    simpa [hE] using minimumBaseDet_nonzero i j k hij hik hjk
  have heq : eisensteinValue ω (minimumBaseDet i j k) =
      u.a * (v.b*w.c-v.c*w.b) - u.b * (v.a*w.c-v.c*w.a) + u.c * (v.a*w.b-v.b*w.a) := by
    dsimp [u, v, w, minimumBaseDet, minimumBasePointValue]
    cases minimumBasePoint i
    cases minimumBasePoint j
    cases minimumBasePoint k
    simp only [eisensteinValue_mul ω hω, eisensteinValue_sub, eisensteinValue_add]
  rw [heq] at hdet
  obtain ⟨h₀, h₁, h₂⟩ := linear_form_zero_of_three_values
    u.a u.b u.c v.a v.b v.c w.a w.b w.c (zCoeff 0) (zCoeff 1) (zCoeff 2) hdet hi hj hk
  funext l
  fin_cases l <;> assumption

/-- The U-linear factor of a line-degree product is zero for the concrete
six base points of the manuscript. -/
theorem line_intersection_linear_factor_zero {K F : Type*} [Field K] [Field F]
    (ω : K) (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (includePoly : MvPolynomial TestVariable K →+* F)
    (hinj : Function.Injective includePoly)
    (zCoeff : Fin 3 → K) {i j : Fin 6} (hij : i ≠ j)
    (constantWeight linearWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + linearWeight k =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k)
    (regular : MvPolynomial TestVariable K)
    (hregular : includePoly regular =
      includePoly ((∏ k : Fin 6, X (.inl k) ^ linearWeight k) *
        linearNumerator zCoeff (minimumBaseLinearValue ω zCoeff)) /
        includePoly (∏ k : Fin 6, X (.inl k))) : regular = 0 := by
  obtain ⟨hi, hj, k, hki, hkj, hk⟩ := line_intersection_three_zeroes
    includePoly hinj zCoeff (minimumBaseLinearValue ω zCoeff)
    constantWeight linearWeight hweight hpositive regular hregular
  have hzero := minimum_linear_form_zero ω hω hbasis zCoeff i j k hij hki.symm hkj.symm hi hj hk
  apply hinj
  rw [hregular, hzero]
  simp [linearNumerator, minimumBaseLinearValue]


def basePointCoordinate {K : Type*} [Field K] (ω : K) (j : Fin 6) : Fin 3 → K :=
  let p := minimumBasePointValue ω j
  ![p.a, p.b, p.c]

/-- The shifted coordinates U in a field containing the polynomial ring. -/
noncomputable def minimumShiftedCoordinate {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F) (k : Fin 3) : F :=
  includePoly (X (.inr (.inr k))) +
    ∑ j : Fin 6, algebraMap K F (basePointCoordinate ω j k) *
      includePoly (X (.inr (.inl j))) / includePoly (X (.inl j))

/-- The intersection from Section 3, represented as polynomials whose images
belong to the field generated by the six e's and three U's. -/
noncomputable def minimumIntersection {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F) :
    Subalgebra K (MvPolynomial TestVariable K) :=
  (IntermediateField.adjoin K
    (Set.range (fun i : Fin 6 => includePoly (X (.inl i))) ∪
      Set.range (minimumShiftedCoordinate ω includePoly))).toSubalgebra.comap includePoly

theorem minimum_e_mem_intersection {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F) (i : Fin 6) :
    X (.inl i) ∈ minimumIntersection ω includePoly :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)


/-- The joining-line equation, as coefficients of the linear functional
T ↦ det(bᵢ,bⱼ,T). -/
def minimumLineCoefficients {K : Type*} [Field K] (ω : K) (i j : Fin 6) : Fin 3 → K :=
  let u := minimumBasePointValue ω i
  let v := minimumBasePointValue ω j
  ![u.b*v.c-u.c*v.b, u.c*v.a-u.a*v.c, u.a*v.b-u.b*v.a]

private theorem lineCoefficients_at_endpoints {K : Type*} [Field K] (ω : K) (i j : Fin 6) :
    (∑ k : Fin 3, minimumLineCoefficients ω i j k * basePointCoordinate ω i k) = 0 ∧
      (∑ k : Fin 3, minimumLineCoefficients ω i j k * basePointCoordinate ω j k) = 0 := by
  constructor <;> simp [Fin.sum_univ_succ, minimumLineCoefficients, basePointCoordinate] <;> ring

/-- Clear precisely the four permitted poles of the joining-line equation.
The yᵢ and yⱼ terms are absent because the linear form vanishes there. -/
noncomputable def minimumLinePolynomial {K : Type*} [Field K] (ω : K) (i j : Fin 6) :
    MvPolynomial TestVariable K :=
  let slots := (Finset.univ.erase i).erase j
  let coeff := minimumLineCoefficients ω i j
  (∏ l ∈ slots, X (.inl l)) * (∑ k : Fin 3, C (coeff k) * X (.inr (.inr k))) +
    ∑ l ∈ slots, (∏ m ∈ slots.erase l, X (.inl m)) *
      (C (∑ k : Fin 3, coeff k * basePointCoordinate ω l k) * X (.inr (.inl l)))

/-- In the function field the polynomial line coordinate is the cleared
line equation in the shifted coordinates. -/
theorem minimum_line_polynomial_image {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) (i j : Fin 6) :
    includePoly (minimumLinePolynomial ω i j) =
      (∏ l ∈ (Finset.univ.erase i).erase j, includePoly (X (.inl l))) *
        ∑ k : Fin 3, algebraMap K F (minimumLineCoefficients ω i j k) *
          minimumShiftedCoordinate ω includePoly k := by
  let slots := (Finset.univ.erase i).erase j
  let coeff := minimumLineCoefficients ω i j
  let E (l : Fin 6) := includePoly (X (.inl l))
  let Y (l : Fin 6) := includePoly (X (.inr (.inl l)))
  let Z (k : Fin 3) := includePoly (X (.inr (.inr k)))
  let c : K →+* F := algebraMap K F
  let weight := ∏ l ∈ slots, E l
  have hvalue : includePoly (minimumLinePolynomial ω i j) =
      weight * ∑ k : Fin 3, c (coeff k) * minimumShiftedCoordinate ω includePoly k := by
    have hC (x : K) : includePoly (C x) = c x := includePoly.commutes x
    simp only [minimumLinePolynomial, map_add, map_mul, map_prod, map_sum, hC]
    change weight * (∑ k : Fin 3, c (coeff k) * Z k) +
      (∑ l ∈ slots, (∏ m ∈ slots.erase l, E m) *
        ((∑ k : Fin 3, c (coeff k) * c (basePointCoordinate ω l k)) * Y l)) = _
    simp_rw [← map_mul c, ← map_sum c]
    simp only [minimumShiftedCoordinate, show algebraMap K F = c from rfl,
      show ∀ k, includePoly (X (.inr (.inr k))) = Z k from fun _ => rfl,
      show ∀ l, includePoly (X (.inr (.inl l))) = Y l from fun _ => rfl,
      show ∀ l, includePoly (X (.inl l)) = E l from fun _ => rfl,
      mul_add, Finset.sum_add_distrib]
    have hexpand : ∀ l : Fin 6, ∑ k : Fin 3,
        c (coeff k) * (c (basePointCoordinate ω l k) * Y l / E l) =
          c (∑ k : Fin 3, coeff k * basePointCoordinate ω l k) * Y l / E l := by
      intro l
      simp only [map_sum, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
    have hswap : (∑ k : Fin 3, c (coeff k) *
        ∑ l : Fin 6, c (basePointCoordinate ω l k) * Y l / E l) =
        ∑ l : Fin 6, c (∑ k : Fin 3, coeff k * basePointCoordinate ω l k) * Y l / E l := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => hexpand l
    rw [hswap]
    have hend := lineCoefficients_at_endpoints ω i j
    have hsubset : (∑ l ∈ slots,
        c (∑ k : Fin 3, coeff k * basePointCoordinate ω l k) * Y l / E l) =
        ∑ l : Fin 6, c (∑ k : Fin 3, coeff k * basePointCoordinate ω l k) * Y l / E l := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hnot
      have hpair : l = i ∨ l = j := by
        by_cases hi : l = i
        · exact Or.inl hi
        · exact Or.inr (by simpa [slots, hi] using hnot)
      rcases hpair with rfl | rfl
      · simp [coeff, hend.1]
      · simp [coeff, hend.2]
    rw [← hsubset]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hE : E l ≠ 0 := (map_ne_zero_iff includePoly hinj).mpr (X_ne_zero _)
    rw [show weight = (∏ m ∈ slots.erase l, E m) * E l from
      (Finset.prod_erase_mul slots E hl).symm]
    field_simp
  exact hvalue

theorem minimum_line_mem_intersection {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) (i j : Fin 6) :
    minimumLinePolynomial ω i j ∈ minimumIntersection ω includePoly := by
  let S := IntermediateField.adjoin K
    (Set.range (fun l : Fin 6 => includePoly (X (.inl l))) ∪
      Set.range (minimumShiftedCoordinate ω includePoly))
  change includePoly (minimumLinePolynomial ω i j) ∈ S
  rw [minimum_line_polynomial_image ω includePoly hinj]
  exact S.mul_mem (prod_mem fun l _ => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩))
    (sum_mem fun k _ => S.mul_mem (S.algebraMap_mem _)
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)))


/-- The five pairs from the gcd table in the manuscript. -/
def minimumLinePair : Fin 5 → Fin 6 × Fin 6 :=
  ![(0, 1), (2, 3), (4, 5), (0, 2), (1, 3)]

theorem minimum_table_lines_mem_intersection {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) (l : Fin 5) :
    minimumLinePolynomial ω (minimumLinePair l).1 (minimumLinePair l).2 ∈
      minimumIntersection ω includePoly :=
  minimum_line_mem_intersection ω includePoly hinj _ _


theorem minimum_line_value_at_third_ne_zero {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ l : Fin 3, minimumLineCoefficients ω i j l * basePointCoordinate ω k l) ≠ 0 := by
  have hdet : (∑ l : Fin 3, minimumLineCoefficients ω i j l * basePointCoordinate ω k l) =
      eisensteinValue ω (minimumBaseDet i j k) := by
    simp only [Fin.sum_univ_succ, minimumLineCoefficients, basePointCoordinate,
      minimumBasePointValue, minimumBaseDet]
    cases minimumBasePoint i
    cases minimumBasePoint j
    cases minimumBasePoint k
    simp [eisensteinValue_mul ω hω, eisensteinValue_sub, eisensteinValue_add]
    ring
  intro hz
  rw [hdet] at hz
  have hE : minimumBaseDet i j k = (⟨0, 0⟩ : Eisenstein ℤ) :=
    hbasis (hz.trans (by simp [eisensteinValue]))
  simpa [hE] using minimumBaseDet_nonzero i j k hij hik hjk

/-- A joining line does not vanish at a third distinct base point. -/
theorem minimumLinePolynomial_ne_zero {K : Type*} [Field K] (ω : K)
    (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (i j : Fin 6) (hij : i ≠ j) : minimumLinePolynomial ω i j ≠ 0 := by
  have third : ∀ i j : Fin 6, ∃ k : Fin 6, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, hik, hjk⟩ := third i j
  let point : TestVariable → K := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 0)
    (basePointCoordinate ω k))
  intro hz
  apply minimum_line_value_at_third_ne_zero ω hω hbasis i j k hij hik hjk
  simpa [minimumLinePolynomial, point] using congrArg (eval point) hz

end FourCubes.Minimum

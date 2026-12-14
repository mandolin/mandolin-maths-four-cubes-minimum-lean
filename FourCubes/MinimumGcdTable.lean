module

public import FourCubes.MinimumArithmetic
public import FourCubes.MinimumCotangent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import FourCubes.MinimumSpecialization

@[expose] public section

namespace FourCubes.Minimum

abbrev gcdTable_E := Eisenstein.IntegerRing

/-- Data from the eleven rows of Section 2, using zero-based coordinates. -/
structure MinimumGcdRow where
  leftFirst : Fin 4
  leftSecond : Fin 4
  rightFirst : Fin 4
  rightSecond : Fin 4
  leftRoot : Fin 3
  rightRoot : Fin 3
  linePair : Option (Fin 6 × Fin 6)
  doublePoint : Option (Fin 6)

def minimumGcdRow : Fin 11 → MinimumGcdRow :=
  ![⟨0,1,2,3,0,0,some (0,1),none⟩,
    ⟨0,1,2,3,1,2,none,some 3⟩,
    ⟨0,1,2,3,2,1,none,some 2⟩,
    ⟨0,2,1,3,0,0,some (4,5),none⟩,
    ⟨0,2,1,3,1,0,some (0,2),none⟩,
    ⟨0,2,1,3,1,1,none,some 0⟩,
    ⟨0,2,1,3,2,0,some (1,3),none⟩,
    ⟨0,2,1,3,2,2,none,some 1⟩,
    ⟨0,3,1,2,0,0,some (2,3),none⟩,
    ⟨0,3,1,2,1,2,none,some 5⟩,
    ⟨0,3,1,2,2,1,none,some 4⟩]

def minimumSelectPair {R : Type*} [CommRing R] (ω : R) (r : MinimumGcdRow)
    (q : Quadruple R) : R × R :=
  let coord : Fin 4 → R := ![q.x, q.y, q.z, q.w]
  (coord r.leftFirst + pairRoot ω r.leftRoot * coord r.leftSecond,
    coord r.rightFirst + pairRoot ω r.rightRoot * coord r.rightSecond)

def minimumRowPair {R : Type*} [CommRing R] (ω : R) (r : MinimumGcdRow)
    (v : Triple R) : R × R :=
  minimumSelectPair ω r (cubic v)

def integralMinimumBasePoint (i : Fin 6) : Triple gcdTable_E :=
  let p := minimumBasePoint i
  ⟨⟨p.a.re, p.a.im⟩, ⟨p.b.re, p.b.im⟩, ⟨p.c.re, p.c.im⟩⟩

def gcdTable_addTriple {R : Type*} [Add R] (x y : Triple R) : Triple R :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩

def gcdTable_subTriple {R : Type*} [Sub R] (x y : Triple R) : Triple R :=
  ⟨x.a-y.a, x.b-y.b, x.c-y.c⟩

def gcdTable_axes {R : Type*} [Zero R] [One R] : Fin 3 → Triple R :=
  ![⟨1,0,0⟩, ⟨0,1,0⟩, ⟨0,0,1⟩]

def gcdTable_rowValue (r : Fin 11) (v : Triple gcdTable_E) : gcdTable_E × gcdTable_E :=
  minimumRowPair QuadraticAlgebra.omega (minimumGcdRow r) v

/-- Twice the linear term in the axial direction, with the cubic term
removed by subtracting twice the value at the direction vector. -/
def minimumRowLinearSample (r : Fin 11) (b v : Triple gcdTable_E) : gcdTable_E × gcdTable_E :=
  let p := gcdTable_rowValue r (gcdTable_addTriple b v)
  let q := gcdTable_rowValue r (gcdTable_subTriple b v)
  let t := gcdTable_rowValue r v
  (p.1-q.1-2*t.1, p.2-q.2-2*t.2)

/-- Twice the quadratic term in a direction at a base point where
both cubic values vanish. -/
def minimumRowQuadraticSample (r : Fin 11) (b v : Triple gcdTable_E) : gcdTable_E × gcdTable_E :=
  let p := gcdTable_rowValue r (gcdTable_addTriple b v)
  let q := gcdTable_rowValue r (gcdTable_subTriple b v)
  (p.1+q.1, p.2+q.2)

set_option maxHeartbeats 1000000 in
theorem minimum_rows_vanish_at_base_points :
    ∀ (r : Fin 11) (b : Fin 6), gcdTable_rowValue r (integralMinimumBasePoint b) = (0,0) := by
  decide

set_option maxHeartbeats 1000000 in
theorem minimum_rows_pencil_cubic_nonzero :
    ∀ r : Fin 11, (gcdTable_rowValue r ⟨7,11,-13⟩).1 ≠ 0 ∧ (gcdTable_rowValue r ⟨7,11,-13⟩).2 ≠ 0 := by
  decide

set_option maxHeartbeats 1500000 in
theorem minimum_rows_linear_samples :
    ∀ (r : Fin 11) (b : Fin 6),
      (∀ k : Fin 3, minimumRowLinearSample r (integralMinimumBasePoint b) (gcdTable_axes k) = (0,0)) ↔
        (minimumGcdRow r).doublePoint = some b := by
  decide

set_option maxHeartbeats 1500000 in
theorem minimum_rows_double_point_quadratic_witness :
    ∀ (r : Fin 11) (b : Fin 6), (minimumGcdRow r).doublePoint = some b →
      ∃ k : Fin 3, minimumRowQuadraticSample r (integralMinimumBasePoint b) (gcdTable_axes k) ≠ (0,0) := by
  decide


def gcdTable_scaleTriple {R : Type*} [Mul R] (s : R) (v : Triple R) : Triple R :=
  ⟨s*v.a, s*v.b, s*v.c⟩

def gcdTable_cubicCoord {R : Type*} [CommRing R] (v : Triple R) : Fin 4 → R :=
  let f := cubic v
  ![f.x, f.y, f.z, f.w]

/-- Exact binary-cubic expansion using evaluations at the two gcdTable_axes and
at the sum and difference of the two directions. -/
private theorem cubicCoord_binary {R : Type*} [CommRing R] (x y : Triple R) (s t : R)
    (i : Fin 4) :
    2*gcdTable_cubicCoord (gcdTable_addTriple (gcdTable_scaleTriple s x) (gcdTable_scaleTriple t y)) i =
      2*s^3*gcdTable_cubicCoord x i +
      s^2*t*(gcdTable_cubicCoord (gcdTable_addTriple x y) i-gcdTable_cubicCoord (gcdTable_subTriple x y) i-2*gcdTable_cubicCoord y i) +
      s*t^2*(gcdTable_cubicCoord (gcdTable_addTriple x y) i+gcdTable_cubicCoord (gcdTable_subTriple x y) i-2*gcdTable_cubicCoord x i) +
      2*t^3*gcdTable_cubicCoord y i := by
  fin_cases i <;> simp [gcdTable_cubicCoord, gcdTable_addTriple, gcdTable_subTriple, gcdTable_scaleTriple, cubic] <;> ring

private theorem rowPair_binary_zero {R : Type*} [CommRing R]
    (cancelTwo : ∀ a : R, 2*a = 0 → a = 0) (ω : R) (row : MinimumGcdRow) (x y : Triple R)
    (hx : minimumRowPair ω row x = (0,0))
    (hy : minimumRowPair ω row y = (0,0))
    (hAdd : minimumRowPair ω row (gcdTable_addTriple x y) = (0,0))
    (hSub : minimumRowPair ω row (gcdTable_subTriple x y) = (0,0))
    (s t : R) :
    minimumRowPair ω row (gcdTable_addTriple (gcdTable_scaleTriple s x) (gcdTable_scaleTriple t y)) = (0,0) := by
  have zeroComb (i j : Fin 4) (u : R)
      (hX : gcdTable_cubicCoord x i + u*gcdTable_cubicCoord x j = 0)
      (hY : gcdTable_cubicCoord y i + u*gcdTable_cubicCoord y j = 0)
      (hA : gcdTable_cubicCoord (gcdTable_addTriple x y) i + u*gcdTable_cubicCoord (gcdTable_addTriple x y) j = 0)
      (hS : gcdTable_cubicCoord (gcdTable_subTriple x y) i + u*gcdTable_cubicCoord (gcdTable_subTriple x y) j = 0) :
      gcdTable_cubicCoord (gcdTable_addTriple (gcdTable_scaleTriple s x) (gcdTable_scaleTriple t y)) i +
        u*gcdTable_cubicCoord (gcdTable_addTriple (gcdTable_scaleTriple s x) (gcdTable_scaleTriple t y)) j = 0 := by
    apply cancelTwo
    linear_combination cubicCoord_binary x y s t i + u*cubicCoord_binary x y s t j +
      (2*s^3-2*s*t^2)*hX + (2*t^3-2*s^2*t)*hY +
      (s^2*t+s*t^2)*hA + (s*t^2-s^2*t)*hS
  exact Prod.ext
    (zeroComb _ _ _ (congrArg Prod.fst hx) (congrArg Prod.fst hy)
      (congrArg Prod.fst hAdd) (congrArg Prod.fst hSub))
    (zeroComb _ _ _ (congrArg Prod.snd hx) (congrArg Prod.snd hy)
      (congrArg Prod.snd hAdd) (congrArg Prod.snd hSub))

set_option maxHeartbeats 1000000 in
private theorem minimum_rows_line_samples :
    ∀ (r : Fin 11) (i j : Fin 6), (minimumGcdRow r).linePair = some (i,j) →
      gcdTable_rowValue r (gcdTable_addTriple (integralMinimumBasePoint i) (integralMinimumBasePoint j)) = (0,0) ∧
      gcdTable_rowValue r (gcdTable_subTriple (integralMinimumBasePoint i) (integralMinimumBasePoint j)) = (0,0) := by
  decide

/-- The five listed lines really are common zero loci of their two
selected cubics for all scalar coordinates, by the binary expansion. -/
theorem minimum_rows_vanish_on_joining_line (r : Fin 11) (i j : Fin 6)
    (h : (minimumGcdRow r).linePair = some (i,j)) (s t : gcdTable_E) :
    gcdTable_rowValue r (gcdTable_addTriple (gcdTable_scaleTriple s (integralMinimumBasePoint i))
      (gcdTable_scaleTriple t (integralMinimumBasePoint j))) = (0,0) := by
  obtain ⟨ha, hs⟩ := minimum_rows_line_samples r i j h
  exact rowPair_binary_zero (fun _ h => (mul_eq_zero.mp h).resolve_left (by decide)) _ _ _ _
    (minimum_rows_vanish_at_base_points r i) (minimum_rows_vanish_at_base_points r j) ha hs s t

section ModularPencil

open Polynomial

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def gcdTable_pencilA : Fin 11 → Fin 4 → ZMod 43 :=
  ![![4,17,3,12],
    ![40,29,15,40],
    ![41,15,1,36],
    ![12,17,33,24],
    ![2,29,23,26],
    ![2,29,23,26],
    ![28,15,6,38],
    ![28,15,6,38],
    ![32,36,17,17],
    ![36,14,13,27],
    ![17,11,32,1]]

def gcdTable_pencilB : Fin 11 → Fin 4 → ZMod 43 :=
  ![![16,41,23,11],
    ![1,16,38,38],
    ![20,19,19,21],
    ![8,41,36,42],
    ![8,41,36,42],
    ![12,19,32,9],
    ![8,41,36,42],
    ![36,16,8,26],
    ![31,22,9,6],
    ![4,20,25,20],
    ![21,34,42,8]]

def gcdTable_pencilU : Fin 11 → Fin 4 → ZMod 43 :=
  ![![39,14,0,0],
    ![9,6,36,0],
    ![12,20,28,0],
    ![6,15,0,0],
    ![1,2,0,0],
    ![17,21,34,0],
    ![3,20,0,0],
    ![3,15,26,0],
    ![34,27,0,0],
    ![25,3,40,0],
    ![33,20,34,0]]

def gcdTable_pencilV : Fin 11 → Fin 4 → ZMod 43 :=
  ![![14,16,0,0],
    ![28,40,30,0],
    ![12,16,38,0],
    ![11,16,0,0],
    ![9,9,0,0],
    ![8,18,26,0],
    ![31,29,0,0],
    ![18,40,5,0],
    ![10,31,0,0],
    ![1,31,32,0],
    ![2,37,28,0]]

def gcdTable_pencilD : Fin 11 → Fin 4 → ZMod 43 :=
  ![![36,1,0,0],
    ![1,0,0,0],
    ![1,0,0,0],
    ![31,1,0,0],
    ![31,1,0,0],
    ![1,0,0,0],
    ![31,1,0,0],
    ![1,0,0,0],
    ![22,1,0,0],
    ![1,0,0,0],
    ![1,0,0,0]]

def gcdTable_pencilQA : Fin 11 → Fin 4 → ZMod 43 :=
  ![![24,1,12,0],
    ![40,29,15,40],
    ![41,15,1,36],
    ![42,20,24,0],
    ![7,34,26,0],
    ![2,29,23,26],
    ![12,32,38,0],
    ![28,15,6,38],
    ![21,30,17,0],
    ![36,14,13,27],
    ![17,11,32,1]]

def gcdTable_pencilQB : Fin 11 → Fin 4 → ZMod 43 :=
  ![![10,14,11,0],
    ![1,16,38,38],
    ![20,19,19,21],
    ![28,24,42,0],
    ![28,24,42,0],
    ![12,19,32,9],
    ![28,24,42,0],
    ![36,16,8,26],
    ![19,6,6,0],
    ![4,20,25,20],
    ![21,34,42,8]]

/-- Horner form for the four coefficients, low to high. -/
noncomputable def gcdTable_pencilPoly (a : Fin 4 → ZMod 43) : Polynomial (ZMod 43) :=
  C (a 0) + X*(C (a 1) + X*(C (a 2) + X*C (a 3)))

def gcdTable_pencilValue (a : Fin 4 → ZMod 43) (t : ZMod 43) : ZMod 43 :=
  a 0 + t*(a 1 + t*(a 2 + t*a 3))

private theorem pencilPoly_eval (a : Fin 4 → ZMod 43) (t : ZMod 43) :
    (gcdTable_pencilPoly a).eval t = gcdTable_pencilValue a t := by simp [gcdTable_pencilPoly, gcdTable_pencilValue, mul_comm t (a 3)]

private theorem pencilPoly_degree_le (a : Fin 4 → ZMod 43) : (gcdTable_pencilPoly a).natDegree ≤ 3 := by
  have step (c : ZMod 43) (p : Polynomial (ZMod 43)) {n : ℕ} (h : p.natDegree ≤ n) :
      (C c + X*p).natDegree ≤ 1+n :=
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le_of_le (by simp) h)
  exact step _ _ (step _ _ (step _ _ (n := 0) (by simp)))

private theorem pencil_eq_of_eval (a b : Polynomial (ZMod 43))
    (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 6)
    (h : ∀ t : ZMod 43, a.eval t = b.eval t) : a = b := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id h
  rw [ZMod.card]
  exact (max_le ha hb).trans_lt (by decide)

set_option maxHeartbeats 2500000 in
private theorem pencil_values_match :
    ∀ (r : Fin 11) (t : ZMod 43),
      minimumRowPair 6 (minimumGcdRow r) ⟨2+7*t,-3+11*t,5-13*t⟩ =
        (gcdTable_pencilValue (gcdTable_pencilA r) t, gcdTable_pencilValue (gcdTable_pencilB r) t) := by
  decide

set_option maxHeartbeats 2500000 in
private theorem pencil_certificate_values :
    ∀ (r : Fin 11) (t : ZMod 43),
      gcdTable_pencilValue (gcdTable_pencilU r) t * gcdTable_pencilValue (gcdTable_pencilA r) t +
          gcdTable_pencilValue (gcdTable_pencilV r) t * gcdTable_pencilValue (gcdTable_pencilB r) t = gcdTable_pencilValue (gcdTable_pencilD r) t ∧
      gcdTable_pencilValue (gcdTable_pencilA r) t = gcdTable_pencilValue (gcdTable_pencilD r) t * gcdTable_pencilValue (gcdTable_pencilQA r) t ∧
      gcdTable_pencilValue (gcdTable_pencilB r) t = gcdTable_pencilValue (gcdTable_pencilD r) t * gcdTable_pencilValue (gcdTable_pencilQB r) t := by
  decide

private theorem pencil_certificate (r : Fin 11) :
    gcdTable_pencilPoly (gcdTable_pencilU r) * gcdTable_pencilPoly (gcdTable_pencilA r) +
        gcdTable_pencilPoly (gcdTable_pencilV r) * gcdTable_pencilPoly (gcdTable_pencilB r) = gcdTable_pencilPoly (gcdTable_pencilD r) ∧
    gcdTable_pencilPoly (gcdTable_pencilA r) = gcdTable_pencilPoly (gcdTable_pencilD r) * gcdTable_pencilPoly (gcdTable_pencilQA r) ∧
    gcdTable_pencilPoly (gcdTable_pencilB r) = gcdTable_pencilPoly (gcdTable_pencilD r) * gcdTable_pencilPoly (gcdTable_pencilQB r) := by
  have single (a) : (gcdTable_pencilPoly a).natDegree ≤ 6 := (pencilPoly_degree_le a).trans (by decide)
  have product (a b) : (gcdTable_pencilPoly a * gcdTable_pencilPoly b).natDegree ≤ 6 :=
    natDegree_mul_le_of_le (pencilPoly_degree_le a) (pencilPoly_degree_le b)
  refine ⟨pencil_eq_of_eval _ _
    (natDegree_add_le_of_degree_le (product _ _) (product _ _)) (single _) ?_,
    pencil_eq_of_eval _ _ (single _) (product _ _) ?_,
    pencil_eq_of_eval _ _ (single _) (product _ _) ?_⟩
  · intro t
    simpa only [eval_add, eval_mul, pencilPoly_eval] using (pencil_certificate_values r t).1
  · intro t
    simpa only [eval_mul, pencilPoly_eval] using (pencil_certificate_values r t).2.1
  · intro t
    simpa only [eval_mul, pencilPoly_eval] using (pencil_certificate_values r t).2.2

private theorem pencilD_shape (r : Fin 11) : gcdTable_pencilD r =
    (if (minimumGcdRow r).linePair.isSome then ![gcdTable_pencilD r 0,1,0,0] else ![1,0,0,0]) := by
  have h : ∀ r : Fin 11, gcdTable_pencilD r =
      (if (minimumGcdRow r).linePair.isSome then ![gcdTable_pencilD r 0,1,0,0] else ![1,0,0,0]) := by decide
  exact h r

/-- The common divisor certified by the modular Bézout identities has
degree zero in exceptional rows and one in line rows. -/
private theorem pencilD_degree (r : Fin 11) :
    (gcdTable_pencilPoly (gcdTable_pencilD r)).natDegree = if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  by_cases h : (minimumGcdRow r).linePair.isSome
  · nth_rw 1 [pencilD_shape r]
    simp only [if_pos h]
    simp [gcdTable_pencilPoly, add_comm]
  · nth_rw 1 [pencilD_shape r]
    simp [gcdTable_pencilPoly, h]

/-- The eleven modular pencil rows have Bézout certificates for the
claimed gcd degrees, and agree with every evaluation of the pencil. -/
theorem minimum_pencil_mod43_certificates (r : Fin 11) :
    ∃ A B D U V : Polynomial (ZMod 43),
      (∀ t, minimumRowPair 6 (minimumGcdRow r) ⟨2+7*t,-3+11*t,5-13*t⟩ =
        (A.eval t, B.eval t)) ∧ D ∣ A ∧ D ∣ B ∧ U*A+V*B = D ∧
      D.natDegree = if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  obtain ⟨h, hA, hB⟩ := pencil_certificate r
  refine ⟨gcdTable_pencilPoly (gcdTable_pencilA r), gcdTable_pencilPoly (gcdTable_pencilB r), gcdTable_pencilPoly (gcdTable_pencilD r),
    gcdTable_pencilPoly (gcdTable_pencilU r), gcdTable_pencilPoly (gcdTable_pencilV r), ?_, ⟨_, hA⟩, ⟨_, hB⟩, h, pencilD_degree r⟩
  intro t
  simpa only [pencilPoly_eval] using pencil_values_match r t


/-- The polynomial pair obtained by substituting the manuscript's pencil. -/
noncomputable def minimumPencilPair {R : Type*} [CommRing R] (ω : R) (r : Fin 11) :
    Polynomial R × Polynomial R :=
  minimumRowPair (C ω) (minimumGcdRow r) ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩

private theorem pencil_cubic_coordinate_degree {R : Type*} [CommRing R] [IsDomain R] (i : Fin 4) :
    (gcdTable_cubicCoord (⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩ : Triple (Polynomial R)) i).natDegree ≤ 3 := by
  let a : Polynomial R := C 2+C 7*X
  let b : Polynomial R := C (-3)+C 11*X
  let c : Polynomial R := C 5-C 13*X
  let p := a^2+a*b+b^2
  let q := p-3*c*(a+b-c)
  have hlin (u v : R) : (C u + C v * (X : Polynomial R)).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le_of_le (p := C v) (q := X) (m := 0) (n := 1) (by simp) (by simp))
  have ha := hlin (2 : R) 7
  have hb := hlin (-3 : R) 11
  have hc : c.natDegree ≤ 1 := by
    change (C (5 : R) - C (13 : R) * X).natDegree ≤ 1
    exact natDegree_sub_le_of_le (p := C (5 : R)) (m := 1) (by simp)
      (natDegree_mul_le_of_le (p := C (13 : R)) (q := X) (m := 0) (n := 1) (by simp) (by simp))
  have hp : p.natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_pow_le_of_le 2 ha) (natDegree_mul_le_of_le ha hb))
      (natDegree_pow_le_of_le 2 hb)
  have h3 : (3 : Polynomial R).natDegree ≤ 0 := by rw [← map_ofNat C]; simp
  have hq : q.natDegree ≤ 2 :=
    natDegree_sub_le_of_le hp (natDegree_mul_le_of_le (natDegree_mul_le_of_le h3 hc)
      (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le ha hb) hc))
  have han : (-(q*b)).natDegree ≤ 3 := by
    rw [natDegree_neg]
    exact natDegree_mul_le_of_le hq hb
  have hcn : (-(q*c)).natDegree ≤ 3 := by
    rw [natDegree_neg]
    exact natDegree_mul_le_of_le hq hc
  fin_cases i
  · change (q*a+p*c).natDegree ≤ 3
    exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hq ha) (natDegree_mul_le_of_le hp hc)
  · change (q*c+p*(c-a)).natDegree ≤ 3
    exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hq hc)
      (natDegree_mul_le_of_le hp (natDegree_sub_le_of_le hc ha))
  · change (-(q*b)-p*c).natDegree ≤ 3
    exact natDegree_sub_le_of_le han (natDegree_mul_le_of_le hp hc)
  · change (-(q*c)+p*(b-c)).natDegree ≤ 3
    exact natDegree_add_le_of_degree_le hcn (natDegree_mul_le_of_le hp (natDegree_sub_le_of_le hb hc))

private theorem minimumPencilPair_degree_le {R : Type*} [CommRing R] [IsDomain R] (ω : R) (r : Fin 11) :
    (minimumPencilPair ω r).1.natDegree ≤ 3 ∧ (minimumPencilPair ω r).2.natDegree ≤ 3 := by
  let v : Triple (Polynomial R) := ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩
  let row := minimumGcdRow r
  have h (i j : Fin 4) (k : Fin 3) :
      (gcdTable_cubicCoord v i + C (pairRoot ω k)*gcdTable_cubicCoord v j).natDegree ≤ 3 := by
    exact natDegree_add_le_of_degree_le (pencil_cubic_coordinate_degree i)
      (natDegree_mul_le_of_le (m := 0) (by simp) (pencil_cubic_coordinate_degree j))
  have hc (k : Fin 3) : pairRoot (C ω) k = C (pairRoot ω k) := by simp [pairRoot]
  change (gcdTable_cubicCoord v row.leftFirst + pairRoot (C ω) row.leftRoot*gcdTable_cubicCoord v row.leftSecond).natDegree ≤ 3 ∧
    (gcdTable_cubicCoord v row.rightFirst + pairRoot (C ω) row.rightRoot*gcdTable_cubicCoord v row.rightSecond).natDegree ≤ 3
  rw [hc, hc]
  exact ⟨h _ _ _, h _ _ _⟩

private theorem minimumRowPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (row : MinimumGcdRow) (v : Triple R) :
    (f (minimumRowPair ω row v).1, f (minimumRowPair ω row v).2) =
      minimumRowPair (f ω) row ⟨f v.a, f v.b, f v.c⟩ := by
  have hc (i : Fin 4) : f (gcdTable_cubicCoord v i) = gcdTable_cubicCoord ⟨f v.a, f v.b, f v.c⟩ i := by
    fin_cases i <;> simp [gcdTable_cubicCoord, cubic, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  apply Prod.ext
  · change f (gcdTable_cubicCoord v row.leftFirst + pairRoot ω row.leftRoot*gcdTable_cubicCoord v row.leftSecond) =
      gcdTable_cubicCoord ⟨f v.a, f v.b, f v.c⟩ row.leftFirst +
        pairRoot (f ω) row.leftRoot*gcdTable_cubicCoord ⟨f v.a, f v.b, f v.c⟩ row.leftSecond
    simp [pairRoot, hc]
  · change f (gcdTable_cubicCoord v row.rightFirst + pairRoot ω row.rightRoot*gcdTable_cubicCoord v row.rightSecond) =
      gcdTable_cubicCoord ⟨f v.a, f v.b, f v.c⟩ row.rightFirst +
        pairRoot (f ω) row.rightRoot*gcdTable_cubicCoord ⟨f v.a, f v.b, f v.c⟩ row.rightSecond
    simp [pairRoot, hc]

private theorem minimumPencilPair_mod43 (r : Fin 11) :
    minimumPencilPair (6 : ZMod 43) r = (gcdTable_pencilPoly (gcdTable_pencilA r), gcdTable_pencilPoly (gcdTable_pencilB r)) := by
  have he (t : ZMod 43) :
      ((minimumPencilPair (6 : ZMod 43) r).1.eval t, (minimumPencilPair (6 : ZMod 43) r).2.eval t) =
        (gcdTable_pencilValue (gcdTable_pencilA r) t, gcdTable_pencilValue (gcdTable_pencilB r) t) := by
    unfold minimumPencilPair
    change (evalRingHom t _, evalRingHom t _) = _
    rw [minimumRowPair_map]
    simpa only [coe_evalRingHom, eval_C, eval_X, map_add, map_sub, map_mul] using pencil_values_match r t
  apply Prod.ext
  · apply pencil_eq_of_eval _ _ ((minimumPencilPair_degree_le _ _).1.trans (by decide))
      ((pencilPoly_degree_le _).trans (by decide))
    intro t
    simpa only [pencilPoly_eval] using congrArg Prod.fst (he t)
  · apply pencil_eq_of_eval _ _ ((minimumPencilPair_degree_le _ _).2.trans (by decide))
      ((pencilPoly_degree_le _).trans (by decide))
    intro t
    simpa only [pencilPoly_eval] using congrArg Prod.snd (he t)


def gcdTable_pencilReduce : gcdTable_E →+* ZMod 43 :=
  (QuadraticAlgebra.lift ⟨(6 : ZMod 43), by decide⟩).toRingHom

private theorem pencilReduce_omega : gcdTable_pencilReduce (QuadraticAlgebra.omega : gcdTable_E) = 6 := by decide

private theorem integralPencil_mod43 (r : Fin 11) :
    ((minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.map gcdTable_pencilReduce,
      (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).2.map gcdTable_pencilReduce) =
      (gcdTable_pencilPoly (gcdTable_pencilA r), gcdTable_pencilPoly (gcdTable_pencilB r)) := by
  have h := minimumRowPair_map (Polynomial.mapRingHom gcdTable_pencilReduce)
    (C (QuadraticAlgebra.omega : gcdTable_E)) (minimumGcdRow r)
    ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩
  have h' : ((minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.map gcdTable_pencilReduce,
      (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).2.map gcdTable_pencilReduce) =
      minimumPencilPair (6 : ZMod 43) r := by
    simpa only [minimumPencilPair, coe_mapRingHom, map_add, map_mul, Polynomial.map_C,
      map_sub, map_neg, map_ofNat, map_X, pencilReduce_omega] using h
  exact h'.trans (minimumPencilPair_mod43 r)

private theorem pencilPoly_coeff3 (a : Fin 4 → ZMod 43) : (gcdTable_pencilPoly a).coeff 3 = a 3 := by
  have h : gcdTable_pencilPoly a = C (a 0) + C (a 1)*X + C (a 2)*X^2 + C (a 3)*X^3 := by
    unfold gcdTable_pencilPoly
    ring
  rw [h]
  simp [coeff_add]

/-- Both selected cubics retain degree three on the integral pencil. -/
theorem minimum_integral_pencil_degrees (r : Fin 11) :
    (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.natDegree = 3 ∧
    (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).2.natDegree = 3 := by
  have lead : ∀ r : Fin 11, gcdTable_pencilA r 3 ≠ 0 ∧ gcdTable_pencilB r 3 ≠ 0 := by decide
  have full (p : Polynomial gcdTable_E) (a : Fin 4 → ZMod 43) (ha : p.map gcdTable_pencilReduce = gcdTable_pencilPoly a)
      (hp : p.natDegree ≤ 3) (hla : a 3 ≠ 0) : p.natDegree = 3 := by
    apply hp.antisymm
    have h : (p.map gcdTable_pencilReduce).natDegree = 3 := ha ▸
      natDegree_eq_of_le_of_coeff_ne_zero (pencilPoly_degree_le _) (pencilPoly_coeff3 _ ▸ hla)
    exact h ▸ natDegree_map_le
  exact ⟨full _ _ (congrArg Prod.fst (integralPencil_mod43 r)) (minimumPencilPair_degree_le _ _).1
    (lead r).1, full _ _ (congrArg Prod.snd (integralPencil_mod43 r)) (minimumPencilPair_degree_le _ _).2
    (lead r).2⟩

/-- The integral pencil has no common factor of degree larger than the
degree in the manuscript. Reduction keeps the full cubic degree, so it
also keeps the degree of every factor of the first polynomial. -/
theorem minimum_integral_pencil_common_degree_le (r : Fin 11)
    (g : Polynomial gcdTable_E)
    (ha : g ∣ (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1)
    (hb : g ∣ (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).2) :
    g.natDegree ≤ if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  have hmod := integralPencil_mod43 r
  have hA : ((minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.map gcdTable_pencilReduce) =
      gcdTable_pencilPoly (gcdTable_pencilA r) := congrArg Prod.fst hmod
  have hB : ((minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).2.map gcdTable_pencilReduce) =
      gcdTable_pencilPoly (gcdTable_pencilB r) := congrArg Prod.snd hmod
  have lead : ∀ r : Fin 11, gcdTable_pencilA r 3 ≠ 0 := by decide
  have degA : (gcdTable_pencilPoly (gcdTable_pencilA r)).natDegree = 3 :=
    natDegree_eq_of_le_of_coeff_ne_zero (pencilPoly_degree_le _) (pencilPoly_coeff3 _ ▸ lead r)
  have hne : (gcdTable_pencilPoly (gcdTable_pencilA r)) ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at degA
    contradiction
  have hfull : ((minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.map gcdTable_pencilReduce).natDegree =
      (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.natDegree := by
    apply le_antisymm natDegree_map_le
    rw [hA, degA]
    exact (minimumPencilPair_degree_le _ _).1
  have hgdegree : (g.map gcdTable_pencilReduce).natDegree = g.natDegree := by
    obtain ⟨b, hb'⟩ := ha
    rw [hb'] at hfull hA
    exact (factor_degrees_of_full_specialization gcdTable_pencilReduce g b (hA ▸ hne) hfull).1
  have ha' := map_dvd (Polynomial.mapRingHom gcdTable_pencilReduce) ha
  have hb' := map_dvd (Polynomial.mapRingHom gcdTable_pencilReduce) hb
  change g.map gcdTable_pencilReduce ∣ _ at ha' hb'
  rw [coe_mapRingHom, hA] at ha'
  rw [coe_mapRingHom, hB] at hb'
  have hD : g.map gcdTable_pencilReduce ∣ gcdTable_pencilPoly (gcdTable_pencilD r) := by
    rw [← (pencil_certificate r).1]
    exact dvd_add (dvd_mul_of_dvd_right ha' _) (dvd_mul_of_dvd_right hb' _)
  have hDne : gcdTable_pencilPoly (gcdTable_pencilD r) ≠ 0 := by
    intro hz
    exact hne ((pencil_certificate r).2.1.trans (by rw [hz, zero_mul]))
  rw [← pencilD_degree r, ← hgdegree]
  exact natDegree_le_of_dvd hD hDne

end ModularPencil

section FractionPencil

open Polynomial

def mapTriple {R S : Type*} (f : R → S) (v : Triple R) : Triple S :=
  ⟨f v.a, f v.b, f v.c⟩

/-- The linear equation of the line joining the first two arguments. -/
def lineDet {R : Type*} [CommRing R] (x y v : Triple R) : R :=
  (x.b*y.c-x.c*y.b)*v.a + (x.c*y.a-x.a*y.c)*v.b + (x.a*y.b-x.b*y.a)*v.c

theorem lineDet_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y v : Triple R) :
    f (lineDet x y v) = lineDet (mapTriple f x) (mapTriple f y) (mapTriple f v) := by
  simp [lineDet, mapTriple]

private theorem line_span {R : Type*} [CommRing R] (x y d v : Triple R)
    (hd : IsUnit (lineDet x y d)) (hv : lineDet x y v = 0) :
    ∃ s t : R, v = gcdTable_addTriple (gcdTable_scaleTriple s x) (gcdTable_scaleTriple t y) := by
  obtain ⟨u, hu⟩ := hd
  let a := lineDet v y d
  let b := lineDet x v d
  refine ⟨↑u⁻¹ * a, ↑u⁻¹ * b, ?_⟩
  suffices he : gcdTable_scaleTriple (lineDet x y d) v =
      gcdTable_addTriple (gcdTable_scaleTriple a x) (gcdTable_scaleTriple b y) by
    have h := congrArg (gcdTable_scaleTriple (↑u⁻¹ : R)) he
    cases v
    simpa [gcdTable_scaleTriple, gcdTable_addTriple, ← hu, mul_add, ← mul_assoc] using h
  have cramer : gcdTable_scaleTriple (lineDet x y d) v =
      gcdTable_addTriple (gcdTable_addTriple (gcdTable_scaleTriple a x) (gcdTable_scaleTriple b y)) (gcdTable_scaleTriple (lineDet x y v) d) := by
    simp only [gcdTable_scaleTriple, gcdTable_addTriple, a, b, lineDet, Triple.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  simpa [hv, gcdTable_addTriple, gcdTable_scaleTriple] using cramer

def gcdTable_pencilOrigin {R : Type*} [CommRing R] : Triple R := ⟨2,-3,5⟩

def pencilDirection {R : Type*} [CommRing R] : Triple R := ⟨7,11,-13⟩

set_option maxHeartbeats 1000000 in
theorem minimum_lines_transverse :
    ∀ (r : Fin 11) (i j : Fin 6), (minimumGcdRow r).linePair = some (i,j) →
      lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection ≠ 0 := by
  decide

theorem minimum_line_endpoints_distinct :
    ∀ (r : Fin 11) (i j : Fin 6), (minimumGcdRow r).linePair = some (i,j) → i ≠ j := by
  decide

private theorem minimum_rowPair_zero_on_line {R : Type*} [CommRing R]
    (f : gcdTable_E →+* R) (h2 : IsUnit (2 : R)) (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) (v : Triple R)
    (hd : IsUnit (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection)))
    (hv : lineDet (mapTriple f (integralMinimumBasePoint i))
      (mapTriple f (integralMinimumBasePoint j)) v = 0) :
    minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r) v = (0,0) := by
  rw [lineDet_map] at hd
  obtain ⟨s, t, rfl⟩ := line_span _ _ _ v hd hv
  have transport (w : Triple gcdTable_E) (hw : gcdTable_rowValue r w = (0,0)) :
      minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r) (mapTriple f w) = (0,0) := by
    unfold mapTriple
    rw [← minimumRowPair_map]
    change (f (gcdTable_rowValue r w).1, f (gcdTable_rowValue r w).2) = (0,0)
    simp [hw]
  obtain ⟨ha, hs⟩ := minimum_rows_line_samples r i j hij
  apply rowPair_binary_zero (fun a ha => (h2.mul_left_cancel (ha.trans (mul_zero _).symm))) _ _ _ _
  · exact transport _ (minimum_rows_vanish_at_base_points r i)
  · exact transport _ (minimum_rows_vanish_at_base_points r j)
  · simpa [mapTriple, gcdTable_addTriple] using transport _ ha
  · simpa [mapTriple, gcdTable_subTriple] using transport _ hs

set_option maxHeartbeats 600000 in
/-- The determinant of a joining line divides both selected cubics after
substitution into any ring where 2 and the transverse determinant are units. -/
theorem minimum_rowPair_line_dvd {R : Type*} [CommRing R] (f : gcdTable_E →+* R)
    (h2 : IsUnit (2 : R)) (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) (v : Triple R)
    (hd : IsUnit (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection))) :
    let d := lineDet (mapTriple f (integralMinimumBasePoint i)) (mapTriple f (integralMinimumBasePoint j)) v
    let pair := minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r) v
    d ∣ pair.1 ∧ d ∣ pair.2 := by
  dsimp only
  let d := lineDet (mapTriple f (integralMinimumBasePoint i)) (mapTriple f (integralMinimumBasePoint j)) v
  let I : Ideal R := Ideal.span {d}
  let q := Ideal.Quotient.mk I
  have hqd : q d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hqv := (lineDet_map q (mapTriple f (integralMinimumBasePoint i))
    (mapTriple f (integralMinimumBasePoint j)) v).symm.trans hqd
  have hz := minimum_rowPair_zero_on_line (q.comp f) (map_ofNat q 2 ▸ h2.map q)
    r i j hij (mapTriple q v) (hd.map q) hqv
  have he := (minimumRowPair_map q (f QuadraticAlgebra.omega) (minimumGcdRow r) v).trans hz
  exact ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst he)),
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd he))⟩

variable {K : Type*} [Field K] [Algebra gcdTable_E K] [IsFractionRing gcdTable_E K]

/-- The determinant of the joining line, restricted to the manuscript's pencil. -/
noncomputable def minimumPencilLine (K : Type*) [Field K] [Algebra gcdTable_E K] (i j : Fin 6) :
    Polynomial K :=
  let f := algebraMap gcdTable_E K
  let d := lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j)
  C (f (d gcdTable_pencilOrigin)) + C (f (d pencilDirection)) * X

/-- Each of the five line rows has the indicated degree-one common divisor
over the fraction field of the Eisenstein integers. -/
theorem minimum_fraction_pencil_line (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) :
    minimumPencilLine K i j ∣ (minimumPencilPair (algebraMap gcdTable_E K QuadraticAlgebra.omega) r).1 ∧
    minimumPencilLine K i j ∣ (minimumPencilPair (algebraMap gcdTable_E K QuadraticAlgebra.omega) r).2 ∧
    (minimumPencilLine K i j).natDegree = 1 := by
  let f := algebraMap gcdTable_E K
  let v : Triple (Polynomial K) := ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩
  have h2 : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using
      (IsFractionRing.injective gcdTable_E K).ne (show (2 : gcdTable_E) ≠ 0 by decide)
  have hd : f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection) ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective gcdTable_E K).ne (minimum_lines_transverse r i j hij)
  have hC2 : IsUnit (2 : Polynomial K) :=
    map_ofNat (C : K →+* Polynomial K) 2 ▸ (isUnit_iff_ne_zero.mpr h2).map C
  have hpair := minimum_rowPair_line_dvd (C.comp f) hC2
    r i j hij v ((isUnit_iff_ne_zero.mpr hd).map C)
  have he : lineDet (mapTriple (C.comp f) (integralMinimumBasePoint i))
      (mapTriple (C.comp f) (integralMinimumBasePoint j)) v = minimumPencilLine K i j := by
    simp only [lineDet, mapTriple, v, minimumPencilLine, gcdTable_pencilOrigin, pencilDirection,
      RingHom.comp_apply, map_add, map_sub, map_mul, map_neg, map_ofNat, f]
    ring
  rw [he] at hpair
  exact ⟨hpair.1, hpair.2, by
    unfold minimumPencilLine
    rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ hd]⟩

set_option maxHeartbeats 600000 in
private theorem minimumPencilPair_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ω : R) (r : Fin 11) :
    ((minimumPencilPair ω r).1.map f, (minimumPencilPair ω r).2.map f) =
      minimumPencilPair (f ω) r := by
  have h := minimumRowPair_map (Polynomial.mapRingHom f)
    (C ω) (minimumGcdRow r) ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩
  simpa only [minimumPencilPair, coe_mapRingHom, map_add, map_mul, Polynomial.map_C,
    map_sub, map_neg, map_ofNat, map_X] using h

/-- Gauss's lemma transfers the integral common-divisor bound to the
characteristic-zero fraction field. -/
theorem minimum_fraction_pencil_common_degree_le (r : Fin 11) (g : Polynomial K)
    (ha : g ∣ (minimumPencilPair (algebraMap gcdTable_E K QuadraticAlgebra.omega) r).1)
    (hb : g ∣ (minimumPencilPair (algebraMap gcdTable_E K QuadraticAlgebra.omega) r).2) :
    g.natDegree ≤ if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  classical
  letI : NormalizedGCDMonoid gcdTable_E := Classical.choice inferInstance
  let f := algebraMap gcdTable_E K
  let G := IsLocalization.integerNormalization (nonZeroDivisors gcdTable_E) g
  obtain ⟨c, hc, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors gcdTable_E) g
  have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have inside {a : gcdTable_E} (h : a ≠ 0) : f a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective gcdTable_E K).ne h
  change G.map f = _ at he
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
  change G.map f = C (f c) * g at he
  have hdeg : G.primPart.natDegree = g.natDegree := by
    rw [natDegree_primPart, ← natDegree_map_eq_of_injective (IsFractionRing.injective gcdTable_E K) G,
      he, natDegree_C_mul (inside hc0)]
  have lower {p : Polynomial gcdTable_E} (hp : p ≠ 0) (h : g ∣ p.map f) : G.primPart ∣ p := by
    have hG : G.primPart.map f ∣ g := by
      rw [← (isUnit_C.mpr (inside hc0).isUnit).dvd_mul_left]
      rw [← he]
      exact map_dvd (Polynomial.mapRingHom f) G.primPart_dvd
    have hP : G.primPart.map f ∣ p.primPart.map f := by
      rw [← (isUnit_C.mpr (inside (mt content_eq_zero_iff.mp hp)).isUnit).dvd_mul_left]
      rw [← map_C, ← Polynomial.map_mul, ← p.eq_C_content_mul_primPart]
      exact hG.trans h
    exact (G.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map hP).trans
      p.primPart_dvd
  have hm := minimumPencilPair_map f (QuadraticAlgebra.omega : gcdTable_E) r
  have hmA : (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.map f =
      (minimumPencilPair (f QuadraticAlgebra.omega) r).1 := congrArg Prod.fst hm
  have hmB : (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).2.map f =
      (minimumPencilPair (f QuadraticAlgebra.omega) r).2 := congrArg Prod.snd hm
  have hdegrees := minimum_integral_pencil_degrees r
  rw [← hdeg]
  exact minimum_integral_pencil_common_degree_le r _ (lower (by
    intro h; simp [h] at hdegrees) (hmA.symm ▸ ha))
    (lower (by intro h; simp [h] at hdegrees) (hmB.symm ▸ hb))

/-- The characteristic-zero pencil gcd degrees in all eleven rows of §2. -/
theorem minimum_fraction_pencil_gcd_degree (K : Type*) [Field K] [Algebra gcdTable_E K]
    [IsFractionRing gcdTable_E K] [DecidableEq K] (r : Fin 11) :
    let p := minimumPencilPair (algebraMap gcdTable_E K QuadraticAlgebra.omega) r
    (EuclideanDomain.gcd p.1 p.2).natDegree = if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  dsimp only
  apply le_antisymm (minimum_fraction_pencil_common_degree_le r _
    (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  split
  · rename_i h
    obtain ⟨⟨i,j⟩, hij⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ha, hb, hd⟩ := minimum_fraction_pencil_line (K := K) r i j hij
    have hp : (minimumPencilPair (algebraMap gcdTable_E K QuadraticAlgebra.omega) r).1 ≠ 0 := by
      rw [← congrArg Prod.fst (minimumPencilPair_map (algebraMap gcdTable_E K) QuadraticAlgebra.omega r)]
      exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective gcdTable_E K)).mpr (by
        intro h; simpa [h] using (minimum_integral_pencil_degrees r).1)
    exact hd ▸ natDegree_le_of_dvd (EuclideanDomain.dvd_gcd ha hb)
      (fun hz => hp (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
  · exact Nat.zero_le _

/-- The pencil's common-divisor bound survives any extension of its
coefficient field, by mapping the univariate Bézout identity. -/
private theorem minimum_pencil_common_degree_le {S : Type*} [Field S]
    (f : gcdTable_E →+* S) (hf : Function.Injective f) (r : Fin 11) (g : Polynomial S)
    (ha : g ∣ (minimumPencilPair (f QuadraticAlgebra.omega) r).1)
    (hb : g ∣ (minimumPencilPair (f QuadraticAlgebra.omega) r).2) :
    g.natDegree ≤ if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  classical
  let j := algebraMap gcdTable_E (FractionRing gcdTable_E)
  let k : FractionRing gcdTable_E →+* S := IsFractionRing.lift hf
  let p := minimumPencilPair (j QuadraticAlgebra.omega) r
  let D := EuclideanDomain.gcd p.1 p.2
  have hk : k (j QuadraticAlgebra.omega) = f QuadraticAlgebra.omega :=
    IsFractionRing.lift_algebraMap hf _
  have hm := minimumPencilPair_map k (j QuadraticAlgebra.omega) r
  rw [hk] at hm
  have hA : p.1.map k = (minimumPencilPair (f QuadraticAlgebra.omega) r).1 := congrArg Prod.fst hm
  have hB : p.2.map k = (minimumPencilPair (f QuadraticAlgebra.omega) r).2 := congrArg Prod.snd hm
  have hgD : g ∣ D.map k := by
    dsimp only [D]
    rw [EuclideanDomain.gcd_eq_gcd_ab, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hA, hB]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  have hD : D ≠ 0 := by
    intro hz
    have ha0 := (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
    have he : (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.map j = p.1 :=
      congrArg Prod.fst (minimumPencilPair_map j QuadraticAlgebra.omega r)
    rw [← he, Polynomial.map_eq_zero_iff (IsFractionRing.injective gcdTable_E (FractionRing gcdTable_E))] at ha0
    simpa [ha0] using (minimum_integral_pencil_degrees r).1
  calc
    g.natDegree ≤ (D.map k).natDegree :=
      natDegree_le_of_dvd hgD ((Polynomial.map_ne_zero_iff k.injective).mpr hD)
    _ ≤ D.natDegree := natDegree_map_le
    _ = _ := minimum_fraction_pencil_gcd_degree _ r

end FractionPencil

section CubicRows

open Polynomial

/-- The two selected cubics before restricting to the pencil. -/
noncomputable def minimumCubicPair {K : Type*} [CommRing K] (ω : K) (r : Fin 11) :
    MvPolynomial (Fin 3) K × MvPolynomial (Fin 3) K :=
  minimumRowPair (MvPolynomial.C ω) (minimumGcdRow r)
    ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩

private theorem minimumCubicPair_degree_le {K : Type*} [CommRing K] (ω : K) (r : Fin 11) :
    (minimumCubicPair ω r).1.totalDegree ≤ 3 ∧ (minimumCubicPair ω r).2.totalDegree ≤ 3 := by
  open MvPolynomial in
  let a : MvPolynomial (Fin 3) K := MvPolynomial.X 0
  let b : MvPolynomial (Fin 3) K := MvPolynomial.X 1
  let c : MvPolynomial (Fin 3) K := MvPolynomial.X 2
  have ha : a.IsHomogeneous 1 := isHomogeneous_X K 0
  have hb : b.IsHomogeneous 1 := isHomogeneous_X K 1
  have hc : c.IsHomogeneous 1 := isHomogeneous_X K 2
  have hp : (a^2+a*b+b^2).IsHomogeneous 2 := (ha.pow 2).add (ha.mul hb) |>.add (hb.pow 2)
  have h3 : (3 : MvPolynomial (Fin 3) K).IsHomogeneous 0 := by
    rw [← map_ofNat MvPolynomial.C]
    exact isHomogeneous_C _ _
  have hq : (a^2+a*b+b^2-3*c*(a+b-c)).IsHomogeneous 2 :=
    hp.sub ((h3.mul hc).mul ((ha.add hb).sub hc))
  have hcoord (i : Fin 4) : (gcdTable_cubicCoord ⟨a,b,c⟩ i).IsHomogeneous 3 := by
    fin_cases i
    · exact (hq.mul ha).add (hp.mul hc)
    · exact (hq.mul hc).add (hp.mul (hc.sub ha))
    · exact (hq.mul hb).neg.sub (hp.mul hc)
    · exact (hq.mul hc).neg.add (hp.mul (hb.sub hc))
  have h (i j : Fin 4) (k : Fin 3) :
      (gcdTable_cubicCoord ⟨a,b,c⟩ i + pairRoot (MvPolynomial.C ω) k*gcdTable_cubicCoord ⟨a,b,c⟩ j).totalDegree ≤ 3 := by
    have he : pairRoot (MvPolynomial.C ω : MvPolynomial (Fin 3) K) k =
        MvPolynomial.C (pairRoot ω k) := by simp [pairRoot]
    rw [he]
    exact ((hcoord i).add ((hcoord j).C_mul _)).totalDegree_le
  exact ⟨h _ _ _, h _ _ _⟩

private theorem natDegree_eval_affine_le {K : Type*} [CommRing K] {σ : Type*}
    (v : σ → Polynomial K) (hv : ∀ i, (v i).natDegree ≤ 1) (p : MvPolynomial σ K) :
    (MvPolynomial.eval₂Hom C v p).natDegree ≤ p.totalDegree := by
  rw [MvPolynomial.eval₂Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ (fun s hs => ?_)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun i _ => by simpa using natDegree_pow_le_of_le (s i) (hv i)).trans
      (MvPolynomial.le_totalDegree hs)))

noncomputable def gcdTable_cubicPencilCoordinate {K : Type*} [CommRing K] (i : Fin 3) :
    Polynomial K := ![C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X] i

private theorem cubicPencilCoordinate_degree_le {K : Type*} [CommRing K] (i : Fin 3) :
    (gcdTable_cubicPencilCoordinate (K := K) i).natDegree ≤ 1 := by
  have h (a b : K) : (C a + C b * X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le_of_le (natDegree_C b).le natDegree_X_le)
  fin_cases i
  · exact h 2 7
  · exact h (-3) 11
  · simpa [gcdTable_cubicPencilCoordinate, sub_eq_add_neg] using h 5 (-13)

private theorem minimumCubicPair_on_pencil {K : Type*} [CommRing K] (ω : K) (r : Fin 11) :
    let q := MvPolynomial.eval₂Hom C gcdTable_cubicPencilCoordinate
    (q (minimumCubicPair ω r).1, q (minimumCubicPair ω r).2) = minimumPencilPair ω r := by
  have h := minimumRowPair_map (MvPolynomial.eval₂Hom C gcdTable_cubicPencilCoordinate)
    (MvPolynomial.C ω) (minimumGcdRow r)
    (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩ : Triple (MvPolynomial (Fin 3) K))
  simpa [minimumCubicPair, minimumPencilPair, gcdTable_cubicPencilCoordinate] using h

private theorem cubicPencil_factor_preserves_degree {K : Type*} [Field K]
    (p q : MvPolynomial (Fin 3) K) (hp : p.totalDegree ≤ 3) (hdiv : q ∣ p)
    (hfull : (MvPolynomial.eval₂Hom C gcdTable_cubicPencilCoordinate p).natDegree = 3) :
    (MvPolynomial.eval₂Hom C gcdTable_cubicPencilCoordinate q).natDegree = q.totalDegree := by
  let f := MvPolynomial.eval₂Hom (C : K →+* Polynomial K) gcdTable_cubicPencilCoordinate
  have degree_le (g) : (f g).natDegree ≤ g.totalDegree :=
    natDegree_eval_affine_le _ cubicPencilCoordinate_degree_le g
  obtain ⟨t, rfl⟩ := hdiv
  have hnt : f (q*t) ≠ 0 := by
    intro h
    change (f (q*t)).natDegree = 3 at hfull
    simp [h] at hfull
  have hq : f q ≠ 0 := by intro h; exact hnt (by simp [h])
  have ht : f t ≠ 0 := by intro h; exact hnt (by simp [h])
  rw [MvPolynomial.totalDegree_mul_of_isDomain (fun h => hq (by rw [h, map_zero]))
    (fun h => ht (by rw [h, map_zero]))] at hp
  change (f (q*t)).natDegree = 3 at hfull
  rw [map_mul, natDegree_mul hq ht] at hfull
  change (f q).natDegree = q.totalDegree
  have h₁ := degree_le q
  have h₂ := degree_le t
  omega

private theorem minimum_pencil_first_degree {K : Type*} [Field K] (f : gcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) :
    (minimumPencilPair (f QuadraticAlgebra.omega) r).1.natDegree = 3 := by
  have h : (minimumPencilPair (QuadraticAlgebra.omega : gcdTable_E) r).1.map f =
      (minimumPencilPair (f QuadraticAlgebra.omega) r).1 :=
    congrArg Prod.fst (minimumPencilPair_map f QuadraticAlgebra.omega r)
  rw [← h, natDegree_map_eq_of_injective hf]
  exact (minimum_integral_pencil_degrees r).1

theorem minimum_cubic_first_ne_zero {K : Type*} [Field K] (f : gcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) :
    (minimumCubicPair (f QuadraticAlgebra.omega) r).1 ≠ 0 := by
  intro hz
  have h := congrArg Prod.fst (minimumCubicPair_on_pencil (f QuadraticAlgebra.omega) r)
  dsimp only at h
  rw [hz, map_zero] at h
  simpa [← h] using minimum_pencil_first_degree f hf r

/-- The gcd candidates for the three-variable cubics, before blowing up the
six base points. The exceptional rows have candidate 1 at this stage. -/
noncomputable def minimumCubicFactor {K : Type*} [CommRing K] (f : gcdTable_E →+* K) (r : Fin 11) :
    MvPolynomial (Fin 3) K :=
  match (minimumGcdRow r).linePair with
  | none => 1
  | some (i,j) =>
    let g := MvPolynomial.C.comp f
    lineDet (mapTriple g (integralMinimumBasePoint i)) (mapTriple g (integralMinimumBasePoint j))
      ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩

private theorem minimumCubicFactor_spec {K : Type*} [Field K] (f : gcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) :
    let g := minimumCubicFactor f r
    let p := minimumCubicPair (f QuadraticAlgebra.omega) r
    g ∣ p.1 ∧ g ∣ p.2 ∧ g.totalDegree = if (minimumGcdRow r).linePair.isSome then 1 else 0 := by
  let σ := Fin 3
  let g : gcdTable_E →+* MvPolynomial σ K := MvPolynomial.C.comp f
  let v : Triple (MvPolynomial σ K) := ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2⟩
  let a : MvPolynomial σ K →+* Polynomial K := MvPolynomial.eval₂Hom C gcdTable_cubicPencilCoordinate
  have hf0 {z : gcdTable_E} (hz : z ≠ 0) : f z ≠ 0 := by simpa only [map_zero] using hf.ne hz
  have h2K : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using hf0 (show (2 : gcdTable_E) ≠ 0 by decide)
  have h2 : IsUnit (2 : MvPolynomial σ K) := by
    simpa only [map_ofNat] using h2K.isUnit.map (MvPolynomial.C : K →+* MvPolynomial σ K)
  dsimp only
  cases h : (minimumGcdRow r).linePair with
  | none => simp [minimumCubicFactor, h]
  | some ij =>
    obtain ⟨i,j⟩ := ij
    let d := lineDet (mapTriple g (integralMinimumBasePoint i)) (mapTriple g (integralMinimumBasePoint j)) v
    have hd := hf0 (minimum_lines_transverse r i j h)
    obtain ⟨ha, hb⟩ := minimum_rowPair_line_dvd g h2 r i j h v (hd.isUnit.map MvPolynomial.C)
    have hfct : minimumCubicFactor f r = d := by simp only [minimumCubicFactor, h, d, g, v]
    rw [hfct]
    refine ⟨ha, hb, ?_⟩
    change d.totalDegree = 1
    have hfull : (a (minimumCubicPair (f QuadraticAlgebra.omega) r).1).natDegree = 3 :=
      congrArg (fun p : Polynomial K × Polynomial K => p.1.natDegree)
        (minimumCubicPair_on_pencil (f QuadraticAlgebra.omega) r) |>.trans
          (minimum_pencil_first_degree f hf r)
    rw [← cubicPencil_factor_preserves_degree _ _ (minimumCubicPair_degree_le _ _).1 ha hfull]
    have he : a d =
        C (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) gcdTable_pencilOrigin)) +
        C (f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection))*X := by
      simp only [d, lineDet, mapTriple, g, v, a, RingHom.comp_apply, map_add, map_mul, map_sub,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', gcdTable_pencilOrigin, pencilDirection,
        map_ofNat, map_neg]
      rw [show gcdTable_cubicPencilCoordinate (K := K) 0 = C 2+C 7*X from rfl,
        show gcdTable_cubicPencilCoordinate (K := K) 1 = C (-3)+C 11*X from rfl,
        show gcdTable_cubicPencilCoordinate (K := K) 2 = C 5-C 13*X from rfl]
      simp only [map_ofNat, map_neg]
      ring
    rw [he, add_comm, natDegree_add_C, natDegree_C_mul_X _ hd]

/-- Before the fifteen-variable substitution the row gcd is exactly the
line equation in a line row and is a unit in an exceptional row. -/
theorem minimum_cubic_common_divisors {K : Type*} [Field K] (f : gcdTable_E →+* K)
    (hf : Function.Injective f) (r : Fin 11) (g : MvPolynomial (Fin 3) K) :
    let p := minimumCubicPair (f QuadraticAlgebra.omega) r
    (g ∣ p.1 ∧ g ∣ p.2) ↔ g ∣ minimumCubicFactor f r := by
  classical
  letI : GCDMonoid (MvPolynomial (Fin 3) K) := UniqueFactorizationMonoid.toGCDMonoid _
  let p := minimumCubicPair (f QuadraticAlgebra.omega) r
  let d := minimumCubicFactor f r
  let G := gcd p.1 p.2
  obtain ⟨hdA, hdB, hddeg⟩ := minimumCubicFactor_spec f hf r
  constructor
  · rintro ⟨ha,hb⟩
    apply (dvd_gcd ha hb).trans
    change G ∣ d
    have he := minimumCubicPair_on_pencil (f QuadraticAlgebra.omega) r
    let a : MvPolynomial (Fin 3) K →+* Polynomial K := MvPolynomial.eval₂Hom C gcdTable_cubicPencilCoordinate
    have eA : a p.1 = (minimumPencilPair (f QuadraticAlgebra.omega) r).1 := congrArg Prod.fst he
    have eB : a p.2 = (minimumPencilPair (f QuadraticAlgebra.omega) r).2 := congrArg Prod.snd he
    have hfull : (a p.1).natDegree = 3 := by rw [eA, minimum_pencil_first_degree f hf]
    have hGdeg := cubicPencil_factor_preserves_degree p.1 G (minimumCubicPair_degree_le _ _).1
      (gcd_dvd_left _ _) hfull
    have hbound := minimum_pencil_common_degree_le f hf r (a G)
      (eA ▸ map_dvd a (gcd_dvd_left p.1 p.2)) (eB ▸ map_dvd a (gcd_dvd_right p.1 p.2))
    have hG : G ≠ 0 := by
      intro hz
      have h := (gcd_eq_zero_iff p.1 p.2).mp hz
      rw [h.1, map_zero, natDegree_zero] at hfull
      contradiction
    obtain ⟨q, hq⟩ := dvd_gcd hdA hdB
    change G = d*q at hq
    have hn := mul_ne_zero_iff.mp (hq ▸ hG)
    have hqdeg : q.totalDegree = 0 := by
      change d.totalDegree = _ at hddeg
      change (a G).natDegree = G.totalDegree at hGdeg
      rw [hGdeg, ← hddeg, hq, MvPolynomial.totalDegree_mul_of_isDomain hn.1 hn.2] at hbound
      omega
    exact ((MvPolynomial.isUnit_iff_totalDegree_of_isReduced).mpr
      ⟨isUnit_iff_ne_zero.mpr (fun hz => hn.2 (by
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hqdeg, hz, map_zero])),
        hqdeg⟩).dvd_mul_right.mp (hq ▸ dvd_refl G)
  · exact fun h => ⟨h.trans hdA, h.trans hdB⟩

end CubicRows

section BasePointPencils

open Polynomial

/-- Restrict a selected row to the affine pencil b + X v. -/
noncomputable def minimumBasePencil (r : Fin 11) (b v : Triple gcdTable_E) :
    Polynomial gcdTable_E × Polynomial gcdTable_E :=
  minimumRowPair (C (QuadraticAlgebra.omega : gcdTable_E)) (minimumGcdRow r)
    (gcdTable_addTriple (mapTriple C b) (gcdTable_scaleTriple X (mapTriple C v)))

private theorem basePencil_combination (b v : Triple gcdTable_E) (i j : Fin 4) (u : gcdTable_E) :
    let Q (t : Triple gcdTable_E) := gcdTable_cubicCoord t i + u*gcdTable_cubicCoord t j
    let T := gcdTable_addTriple (mapTriple C b) (gcdTable_scaleTriple X (mapTriple C v))
    2*(gcdTable_cubicCoord T i + C u*gcdTable_cubicCoord T j) =
      C (2*Q b) + C (Q (gcdTable_addTriple b v)-Q (gcdTable_subTriple b v)-2*Q v)*X +
      C (Q (gcdTable_addTriple b v)+Q (gcdTable_subTriple b v)-2*Q b)*X^2 + C (2*Q v)*X^3 := by
  have hc (w : Triple gcdTable_E) (l : Fin 4) :
      gcdTable_cubicCoord (mapTriple C w) l = C (gcdTable_cubicCoord w l) := by
    fin_cases l <;>
      simp [gcdTable_cubicCoord, mapTriple, cubic, map_add, map_mul, map_pow, map_sub, map_neg, map_ofNat]
  have hAdd : gcdTable_addTriple (mapTriple C b) (mapTriple C v) = mapTriple C (gcdTable_addTriple b v) := by
    simp [mapTriple, gcdTable_addTriple]
  have hSub : gcdTable_subTriple (mapTriple C b) (mapTriple C v) = mapTriple C (gcdTable_subTriple b v) := by
    simp [mapTriple, gcdTable_subTriple]
  have hOne : gcdTable_scaleTriple (1 : Polynomial gcdTable_E) (mapTriple C b) = mapTriple C b := by
    simp [gcdTable_scaleTriple, mapTriple]
  have hx (k : Fin 4) := cubicCoord_binary (mapTriple C b) (mapTriple C v) 1 X k
  simp only [hOne, hAdd, hSub, hc, one_pow, one_mul, pow_two] at hx
  dsimp only
  simp only [map_add, map_sub, map_mul, map_ofNat, pow_two]
  linear_combination hx i + C u * hx j

/-- The linear and quadratic samples are the corresponding coefficients
of the actual polynomial restrictions, multiplied by two. -/
theorem minimum_base_pencil_coefficients (r : Fin 11) (i : Fin 6) (v : Triple gcdTable_E) :
    let b := integralMinimumBasePoint i
    let p := minimumBasePencil r b v
    (2*p.1.coeff 1, 2*p.2.coeff 1) = minimumRowLinearSample r b v ∧
    (2*p.1.coeff 2, 2*p.2.coeff 2) = minimumRowQuadraticSample r b v := by
  dsimp only
  let row := minimumGcdRow r
  let b := integralMinimumBasePoint i
  have atBase : gcdTable_rowValue r b = (0,0) := minimum_rows_vanish_at_base_points r i
  have hl := basePencil_combination b v row.leftFirst row.leftSecond
    (pairRoot QuadraticAlgebra.omega row.leftRoot)
  have hr := basePencil_combination b v row.rightFirst row.rightSecond
    (pairRoot QuadraticAlgebra.omega row.rightRoot)
  have hLeft : gcdTable_cubicCoord b row.leftFirst +
      pairRoot QuadraticAlgebra.omega row.leftRoot*gcdTable_cubicCoord b row.leftSecond = 0 :=
    congrArg Prod.fst atBase
  have hRight : gcdTable_cubicCoord b row.rightFirst +
      pairRoot QuadraticAlgebra.omega row.rightRoot*gcdTable_cubicCoord b row.rightSecond = 0 :=
    congrArg Prod.snd atBase
  constructor <;> apply Prod.ext
  · simpa only [minimumBasePencil, minimumRowPair, minimumSelectPair, gcdTable_cubicCoord, minimumRowLinearSample,
      gcdTable_rowValue, b, row, pairRoot, map_pow, ← map_ofNat C, ← C_mul, coeff_C_mul, coeff_add,
      coeff_C, coeff_X, coeff_X_pow, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide,
      show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] using
      congrArg (fun p : Polynomial gcdTable_E => p.coeff 1) hl
  · simpa only [minimumBasePencil, minimumRowPair, minimumSelectPair, gcdTable_cubicCoord, minimumRowLinearSample,
      gcdTable_rowValue, b, row, pairRoot, map_pow, ← map_ofNat C, ← C_mul, coeff_C_mul, coeff_add,
      coeff_C, coeff_X, coeff_X_pow, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide,
      show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] using
      congrArg (fun p : Polynomial gcdTable_E => p.coeff 1) hr
  · simp only [hLeft, mul_zero, sub_zero] at hl
    simpa only [minimumBasePencil, minimumRowPair, minimumSelectPair, gcdTable_cubicCoord, minimumRowQuadraticSample,
      gcdTable_rowValue, b, row, pairRoot, map_pow, ← map_ofNat C, ← C_mul, coeff_C_mul, coeff_add,
      coeff_C, coeff_X, coeff_X_pow, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide,
      ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] using
      congrArg (fun p : Polynomial gcdTable_E => p.coeff 2) hl
  · simp only [hRight, mul_zero, sub_zero] at hr
    simpa only [minimumBasePencil, minimumRowPair, minimumSelectPair, gcdTable_cubicCoord, minimumRowQuadraticSample,
      gcdTable_rowValue, b, row, pairRoot, map_pow, ← map_ofNat C, ← C_mul, coeff_C_mul, coeff_add,
      coeff_C, coeff_X, coeff_X_pow, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide,
      ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] using
      congrArg (fun p : Polynomial gcdTable_E => p.coeff 2) hr

/-- In every row the finite axial witnesses give a nonzero coefficient
in order one, or in order two at the designated double point. -/
theorem minimum_base_pencil_nonzero_coefficient (r : Fin 11) (i : Fin 6) :
    ∃ v : Triple gcdTable_E,
      let n := if (minimumGcdRow r).doublePoint = some i then 2 else 1
      let p := minimumBasePencil r (integralMinimumBasePoint i) v
      (p.1.coeff n, p.2.coeff n) ≠ (0,0) := by
  classical
  by_cases hi : (minimumGcdRow r).doublePoint = some i
  · obtain ⟨k, hk⟩ := minimum_rows_double_point_quadratic_witness r i hi
    refine ⟨gcdTable_axes k, ?_⟩
    simp only [hi, if_true]
    intro hz
    have h := congrArg (fun z : gcdTable_E × gcdTable_E => (2*z.1,2*z.2)) hz
    exact hk ((minimum_base_pencil_coefficients r i (gcdTable_axes k)).2.symm.trans (by simpa using h))
  · have hn : ¬ ∀ k : Fin 3,
        minimumRowLinearSample r (integralMinimumBasePoint i) (gcdTable_axes k) = (0,0) :=
      fun h => hi ((minimum_rows_linear_samples r i).mp h)
    obtain ⟨k, hk⟩ := not_forall.mp hn
    refine ⟨gcdTable_axes k, ?_⟩
    simp only [hi, if_false]
    intro hz
    have h := congrArg (fun z : gcdTable_E × gcdTable_E => (2*z.1,2*z.2)) hz
    exact hk ((minimum_base_pencil_coefficients r i (gcdTable_axes k)).1.symm.trans (by simpa using h))

end BasePointPencils

section DoublePoint

def gcdTable_cubicLinearSample {R : Type*} [CommRing R] (x v : Triple R) (i : Fin 4) : R :=
  gcdTable_cubicCoord (gcdTable_addTriple x v) i - gcdTable_cubicCoord (gcdTable_subTriple x v) i - 2*gcdTable_cubicCoord v i

private theorem cubicLinearSample_expands {R : Type*} [CommRing R] (x v : Triple R) (i : Fin 4) :
    gcdTable_cubicLinearSample x v i = v.a*gcdTable_cubicLinearSample x (gcdTable_axes 0) i +
      v.b*gcdTable_cubicLinearSample x (gcdTable_axes 1) i + v.c*gcdTable_cubicLinearSample x (gcdTable_axes 2) i := by
  fin_cases i <;> simp [gcdTable_cubicLinearSample, gcdTable_axes, gcdTable_cubicCoord, gcdTable_addTriple, gcdTable_subTriple, cubic] <;> ring

/-- The vanishing of the finite axial samples at the distinguished base
point implies square divisibility along any perturbed direction. -/
theorem minimum_row_double_dvd {R : Type*} [CommRing R] [DecompositionMonoid R]
    (f : gcdTable_E →+* R) (r : Fin 11) (i : Fin 6) (hi : (minimumGcdRow r).doublePoint = some i)
    (v : Triple R) (s t : R) (htwo : IsRelPrime (t^2) (2 : R)) :
    let b := mapTriple f (integralMinimumBasePoint i)
    let q := minimumRowPair (f QuadraticAlgebra.omega) (minimumGcdRow r)
      (gcdTable_addTriple (gcdTable_scaleTriple s b) (gcdTable_scaleTriple t v))
    t^2 ∣ q.1 ∧ t^2 ∣ q.2 := by
  let row := minimumGcdRow r
  let x := integralMinimumBasePoint i
  let b := mapTriple f x
  let w := gcdTable_addTriple (gcdTable_scaleTriple s b) (gcdTable_scaleTriple t v)
  have base := minimum_rows_vanish_at_base_points r i
  have axial := (minimum_rows_linear_samples r i).mpr hi
  have hc (p : Triple gcdTable_E) (j : Fin 4) : f (gcdTable_cubicCoord p j) = gcdTable_cubicCoord (mapTriple f p) j := by
    fin_cases j <;> simp [gcdTable_cubicCoord, mapTriple, cubic, map_ofNat]
  have prove (j k : Fin 4) (u : gcdTable_E) (hu : gcdTable_cubicCoord x j + u*gcdTable_cubicCoord x k = 0)
      (ha : ∀ l : Fin 3, gcdTable_cubicLinearSample x (gcdTable_axes l) j + u*gcdTable_cubicLinearSample x (gcdTable_axes l) k = 0) :
      t^2 ∣ gcdTable_cubicCoord w j + f u*gcdTable_cubicCoord w k := by
    have hb0 : gcdTable_cubicCoord b j + f u*gcdTable_cubicCoord b k = 0 := by
      simpa only [map_add, map_mul, hc, b, map_zero] using congrArg f hu
    have hb1 (l : Fin 3) :
        gcdTable_cubicLinearSample b (gcdTable_axes l) j + f u*gcdTable_cubicLinearSample b (gcdTable_axes l) k = 0 := by
      have hl : mapTriple f (gcdTable_axes l) = gcdTable_axes l := by fin_cases l <;> simp [mapTriple, gcdTable_axes]
      have hp (z : Triple gcdTable_E) :
          f (gcdTable_cubicLinearSample x z j) = gcdTable_cubicLinearSample b (mapTriple f z) j := by
        simp only [gcdTable_cubicLinearSample, map_sub, map_mul, hc, map_ofNat, mapTriple, gcdTable_addTriple, gcdTable_subTriple, map_add, b]
      have hq (z : Triple gcdTable_E) :
          f (gcdTable_cubicLinearSample x z k) = gcdTable_cubicLinearSample b (mapTriple f z) k := by
        simp only [gcdTable_cubicLinearSample, map_sub, map_mul, hc, map_ofNat, mapTriple, gcdTable_addTriple, gcdTable_subTriple, map_add, b]
      simpa only [map_add, map_mul, map_zero, hp, hq, hl] using congrArg f (ha l)
    have hv : gcdTable_cubicLinearSample b v j + f u*gcdTable_cubicLinearSample b v k = 0 := by
      rw [cubicLinearSample_expands b v j, cubicLinearSample_expands b v k]
      linear_combination v.a*hb1 0 + v.b*hb1 1 + v.c*hb1 2
    apply htwo.dvd_of_dvd_mul_left
    refine ⟨s*(gcdTable_cubicCoord (gcdTable_addTriple b v) j + gcdTable_cubicCoord (gcdTable_subTriple b v) j -
        2*gcdTable_cubicCoord b j + f u*(gcdTable_cubicCoord (gcdTable_addTriple b v) k + gcdTable_cubicCoord (gcdTable_subTriple b v) k -
          2*gcdTable_cubicCoord b k)) + 2*t*(gcdTable_cubicCoord v j + f u*gcdTable_cubicCoord v k), ?_⟩
    unfold gcdTable_cubicLinearSample at hv
    dsimp only [w]
    linear_combination cubicCoord_binary b v s t j + f u*cubicCoord_binary b v s t k +
      2*s^3*hb0 + s^2*t*hv
  have hleft := prove row.leftFirst row.leftSecond (pairRoot QuadraticAlgebra.omega row.leftRoot)
    (congrArg Prod.fst base)
  have hright := prove row.rightFirst row.rightSecond (pairRoot QuadraticAlgebra.omega row.rightRoot)
    (congrArg Prod.snd base)
  have hf (k : Fin 3) : f (pairRoot QuadraticAlgebra.omega k) = pairRoot (f QuadraticAlgebra.omega) k := by
    simp [pairRoot]
  constructor
  · have h := hleft fun l => by
      have hz := congrArg Prod.fst (axial l)
      simp only [minimumRowLinearSample, gcdTable_rowValue, minimumRowPair, minimumSelectPair] at hz
      dsimp only [gcdTable_cubicLinearSample, gcdTable_cubicCoord, x, row]
      linear_combination hz
    simpa only [hf, minimumRowPair, minimumSelectPair, gcdTable_cubicCoord, w, row, b, x] using h
  · have h := hright fun l => by
      have hz := congrArg Prod.snd (axial l)
      simp only [minimumRowLinearSample, gcdTable_rowValue, minimumRowPair, minimumSelectPair] at hz
      dsimp only [gcdTable_cubicLinearSample, gcdTable_cubicCoord, x, row]
      linear_combination hz
    simpa only [hf, minimumRowPair, minimumSelectPair, gcdTable_cubicCoord, w, row, b, x] using h

end DoublePoint

end FourCubes.Minimum

module

public import FourCubes.Forward
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace FourCubes.Minimum

variable {K A V : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V]

/-- Taking the linear part at the origin sends any polynomial in the inverse
coordinates into the span of their linear parts. -/
theorem linear_part_of_polynomial_mem_span {m : ℕ}
    (atOrigin : A →ₐ[K] K) (linearPart : A →ₗ[K] V)
    (hconstant : ∀ c : K, linearPart (algebraMap K A c) = 0)
    (hmul : ∀ a b, linearPart (a * b) =
      atOrigin a • linearPart b + atOrigin b • linearPart a)
    (g : Fin m → A) (F : MvPolynomial (Fin m) K) :
    linearPart (MvPolynomial.aeval g F) ∈ Submodule.span K (Set.range (linearPart ∘ g)) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [hconstant]
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hP hQ
  | mul_X P i ih =>
    rw [map_mul, MvPolynomial.aeval_X, hmul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.smul_mem _ _ ih)

/-- The final cotangent-space contradiction in the paper: independent linear
parts of the table functions bound the number of polynomial inverse coordinates. -/
theorem inverse_coordinate_bound {n m : ℕ}
    (atOrigin : A →ₐ[K] K) (linearPart : A →ₗ[K] V)
    (hconstant : ∀ c : K, linearPart (algebraMap K A c) = 0)
    (hmul : ∀ a b, linearPart (a * b) =
      atOrigin a • linearPart b + atOrigin b • linearPart a)
    (table : Fin n → A) (g : Fin m → A)
    (hind : LinearIndependent K (linearPart ∘ table))
    (hfactor : ∀ j, ∃ F : MvPolynomial (Fin m) K, table j = MvPolynomial.aeval g F) :
    n ≤ m := by
  let W := Submodule.span K (Set.range (linearPart ∘ g))
  have hmem (j : Fin n) : linearPart (table j) ∈ W := by
    obtain ⟨F, hF⟩ := hfactor j
    rw [hF]
    exact linear_part_of_polynomial_mem_span atOrigin linearPart hconstant hmul g F
  let lifted (j : Fin n) : W := ⟨linearPart (table j), hmem j⟩
  have hlift : LinearIndependent K lifted :=
    LinearIndependent.of_comp W.subtype hind
  haveI : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
  simpa using hlift.fintype_card_le_finrank.trans (finrank_range_le_card (linearPart ∘ g))


/-- The six base points in Section 2, in the integral Eisenstein basis. -/
def minimumBasePoint : Fin 6 → Triple (Eisenstein ℤ) :=
  ![⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
    ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩,
    ⟨⟨-1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩,
    ⟨⟨0, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩,
    ⟨⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 0⟩⟩]

def minimumBaseDet (i j k : Fin 6) : Eisenstein ℤ :=
  let ⟨a, b, c⟩ := minimumBasePoint i
  let ⟨d, e, f⟩ := minimumBasePoint j
  let ⟨g, h, l⟩ := minimumBasePoint k
  a * (e*l - f*h) - b * (d*l - f*g) + c * (d*h - e*g)

/-- Check all the triples needed by the line-coordinate argument. -/
theorem minimumBaseDet_nonzero :
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      (minimumBaseDet i j k).re ≠ 0 ∨ (minimumBaseDet i j k).im ≠ 0 := by
  decide

/-- The last grade is the U-degree. These are the actual six exceptional
and five line degrees, in table-coordinate order. -/
def minimumTableDegree (i : Fin 11) (k : Fin 7) : ℕ :=
  if i.val < 6 then
    if k.val = i.val then 1 else 0
  else
    let pairs : Fin 5 → Fin 6 × Fin 6 := ![(0, 1), (2, 3), (4, 5), (0, 2), (1, 3)]
    let pair := pairs ⟨i.val - 6, by omega⟩
    if k.val = pair.1.val ∨ k.val = pair.2.val then 0 else 1

theorem minimumTableDegree_injective : Function.Injective minimumTableDegree := by
  decide


/-- In a product of the line multidegree, the U-degree-zero factor must
use a slot outside the line. The U-linear factor loses that slot as well
as the two line slots. -/
theorem line_degree_loses_third_slot {i j : Fin 6}
    (constantWeight linearWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + linearWeight k =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k) :
    linearWeight i = 0 ∧ linearWeight j = 0 ∧
      ∃ k, k ≠ i ∧ k ≠ j ∧ linearWeight k = 0 := by
  have hi := hweight i
  have hj := hweight j
  simp at hi hj
  obtain ⟨k, hk⟩ := hpositive
  have hki : k ≠ i := by
    rintro rfl
    omega
  have hkj : k ≠ j := by
    rintro rfl
    omega
  have hkWeight := hweight k
  simp [hki, hkj] at hkWeight
  exact ⟨by omega, by omega, k, hki, hkj, by omega⟩

end FourCubes.Minimum

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Bounds.Basic
public import FourCubes.MinimumHilbertPrime
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

@[expose] public section

namespace FourCubesMinimum.Palomar

open MvPolynomial

/-- The four-cube equation on an ordered integer quadruple. -/
def IsSolution (x : Fin 4 → ℤ) : Prop := ∑ i, (x i)^3 = 0

/-- A tuple is primitive if every common divisor divides one. -/
def IsPrimitive (x : Fin 4 → ℤ) : Prop := ∀ d : ℤ, (∀ i, d ∣ x i) → d ∣ 1

/-- A finite family of rational polynomial maps, each with at most
`bound` free integer parameters. Every map takes integer values and
produces a solution at every integer input. The required targets may
be reached up to permutation. -/
def HasCover (target : (Fin 4 → ℤ) → Prop) (bound : ℕ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (f : (b : Fin m) → Fin 4 → MvPolynomial (Fin (n b)) ℚ),
    (∀ b, n b ≤ bound) ∧
    (∀ b (t : Fin (n b) → ℤ), ∑ i, ((f b i).eval (fun j => (t j : ℚ)))^3 = 0) ∧
    (∀ b (t : Fin (n b) → ℤ), ∃ v : Fin 4 → ℤ,
      ∀ i, (f b i).eval (fun j => (t j : ℚ)) = (v i : ℚ)) ∧
    ∀ q : Fin 4 → ℤ, IsSolution q → target q →
      ∃ (b : Fin m) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        ∀ i, (f b (π i)).eval (fun j => (t j : ℚ)) = (q i : ℚ)

/-- The two unqualified minimum-parameter claims in v1.1. -/
def SharpParameters : Prop :=
  IsLeast {n | HasCover IsPrimitive n} 10 ∧ IsLeast {n | HasCover (fun _ => True) n} 11

/-- The two bounds, with all analytic inputs discharged by the pinned Tau Ceti proof library. -/
theorem sharp_parameters : SharpParameters := by
  letI : NumberField.Chebotarev.DensityInputs ℚ := by
    refine ⟨TauCeti.tendsto_primeCount_univ_atTop ℚ, ?_⟩
    intro L _ _ _ _ C
    exact NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet (K := ℚ) (L := L) C
  change FourCubesStatement.SharpParameters
  exact FourCubesStatement.sharp_parameters

#print axioms sharp_parameters

end FourCubesMinimum.Palomar

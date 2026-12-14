module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring

@[expose] public section

namespace FourCubes.Minimum

/-- On the affine line r + Mtd, an inverse of M modulo q lets the
direction prescribe any desired endpoint residue at t = 1. -/
theorem affine_endpoint_residue {M q inverse : ℤ} (h : M*inverse ≡ 1 [ZMOD q])
    {ι : Type*} (r target : ι → ℤ) :
    ∃ d : ι → ℤ, ∀ j, r j + M*d j ≡ target j [ZMOD q] := by
  refine ⟨fun j => inverse*(target j-r j), ?_⟩
  intro j
  simpa only [mul_assoc, one_mul, add_sub_cancel] using
    (Int.ModEq.refl (r j)).add (h.mul (Int.ModEq.refl (target j-r j)))

/-- Combine coordinatewise direction residues at finitely many coprime moduli. -/
theorem direction_chinese_remainder {ι κ : Type*} (primes : Finset ι)
    (modulus : ι → ℕ) (residue : ι → κ → ℕ)
    (hn : ∀ i ∈ primes, modulus i ≠ 0)
    (hc : Set.Pairwise (↑primes : Set ι) fun i j => (modulus i).Coprime (modulus j)) :
    ∃ d : κ → ℤ, ∀ i ∈ primes, ∀ j,
      d j ≡ (residue i j : ℤ) [ZMOD (modulus i : ℤ)] := by
  let solution (j : κ) := Nat.chineseRemainderOfFinset (fun i => residue i j) modulus primes hn hc
  exact ⟨fun j => (solution j).val, fun i hi j => Int.natCast_modEq_iff.mpr ((solution j).property i hi)⟩

end FourCubes.Minimum

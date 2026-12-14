/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Int.ModEq

public import Mathlib.Tactic.LinearCombination

/-!
# Properties of integer points holding on arithmetic progressions

A property `P` of points of `ℤ^r` *holds on a progression* if it holds at every `t ≡ b (mod a)`
for some `a ≥ 1` and `b ∈ ℤ^r`, and *holds on subprogressions* if every arithmetic progression
contains one on which it holds. The second notion is stable under finite conjunctions, which is
how the conditions in Hilbert's irreducibility theorem are combined.

## Main definitions

* `POLY.HoldsOnProgression P`: `P` holds on an arithmetic progression.
* `POLY.HoldsOnSubprogressions P`: every arithmetic progression contains one on which `P` holds.

## Main results

* `POLY.holdsOnSubprogressions_forall_mem`: finitely many properties holding on
  subprogressions hold together on subprogressions.
* `POLY.holdsOnSubprogressions_of_forall`: a property whose pullbacks along all affine maps
  `t ↦ b + a t` hold on progressions holds on subprogressions.
-/

@[expose] public section

namespace POLY

section Progression

variable {r : ℕ}

/-- The property `P` of points of `ℤ^r` holds on a whole arithmetic progression: there are
`a ≥ 1` and `b ∈ ℤ^r` with `P t` for every `t ≡ b (mod a)`. -/
@[expose] def HoldsOnProgression (P : (Fin r → ℤ) → Prop) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ ∃ b : Fin r → ℤ, ∀ t : Fin r → ℤ, (∀ i, t i ≡ b i [ZMOD a]) → P t

/-- Every arithmetic progression `t ≡ b (mod a)` in `ℤ^r` contains an arithmetic progression
`t ≡ b' (mod a')`, with `a ∣ a'` and `b' ≡ b (mod a)`, on which the property `P` holds. -/
@[expose] def HoldsOnSubprogressions (P : (Fin r → ℤ) → Prop) : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ b : Fin r → ℤ, ∃ a' : ℕ, 1 ≤ a' ∧ a ∣ a' ∧ ∃ b' : Fin r → ℤ,
    (∀ i, b' i ≡ b i [ZMOD a]) ∧ ∀ t : Fin r → ℤ, (∀ i, t i ≡ b' i [ZMOD a']) → P t

/-- A property holding on a subprogression of every progression holds on a progression. -/
theorem HoldsOnSubprogressions.holdsOnProgression {P : (Fin r → ℤ) → Prop}
    (hP : HoldsOnSubprogressions P) : HoldsOnProgression P := by
  obtain ⟨a, ha, -, b, -, h⟩ := hP 1 le_rfl 0
  exact ⟨a, ha, b, h⟩

/-- `HoldsOnSubprogressions` is monotone in the property. -/
theorem HoldsOnSubprogressions.mono {P Q : (Fin r → ℤ) → Prop}
    (hP : HoldsOnSubprogressions P) (hPQ : ∀ t, P t → Q t) : HoldsOnSubprogressions Q := by
  intro a ha b
  obtain ⟨a', ha', hdvd, b', hb', h⟩ := hP a ha b
  exact ⟨a', ha', hdvd, b', hb', fun t ht ↦ hPQ t (h t ht)⟩

/-- Two properties holding on subprogressions of every progression hold together on
subprogressions of every progression. -/
theorem HoldsOnSubprogressions.and {P Q : (Fin r → ℤ) → Prop}
    (hP : HoldsOnSubprogressions P) (hQ : HoldsOnSubprogressions Q) :
    HoldsOnSubprogressions fun t ↦ P t ∧ Q t := by
  intro a ha b
  obtain ⟨a₁, ha₁, hdvd₁, b₁, hb₁, h₁⟩ := hP a ha b
  obtain ⟨a₂, ha₂, hdvd₂, b₂, hb₂, h₂⟩ := hQ a₁ ha₁ b₁
  refine ⟨a₂, ha₂, hdvd₁.trans hdvd₂, b₂,
    fun i ↦ ((hb₂ i).of_dvd (Int.natCast_dvd_natCast.2 hdvd₁)).trans (hb₁ i),
    fun t ht ↦ ⟨h₁ t fun i ↦ ((ht i).of_dvd (Int.natCast_dvd_natCast.2 hdvd₂)).trans (hb₂ i),
      h₂ t ht⟩⟩

/-- The true property holds on every progression. -/
theorem holdsOnSubprogressions_true : HoldsOnSubprogressions fun _ : Fin r → ℤ ↦ True :=
  fun a ha b ↦ ⟨a, ha, dvd_rfl, b, fun _ ↦ rfl, fun _ _ ↦ trivial⟩

/-- Finitely many properties holding on subprogressions of every progression hold together on
subprogressions of every progression. -/
theorem holdsOnSubprogressions_forall_mem {J : Type*} (S : Finset J)
    {P : J → (Fin r → ℤ) → Prop} (hP : ∀ j ∈ S, HoldsOnSubprogressions (P j)) :
    HoldsOnSubprogressions fun t ↦ ∀ j ∈ S, P j t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact holdsOnSubprogressions_true.mono fun _ _ j hj ↦ absurd hj (by simp)
  | insert j S hj ih =>
    refine ((hP j (by simp)).and (ih fun k hk ↦ hP k (by simp [hk]))).mono ?_
    rintro t ⟨h₁, h₂⟩ k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    exacts [h₁, h₂ k hk]

/-- If, for every progression `b + a ℤ^r`, the property `P` pulled back along `t ↦ b + a t`
holds on a progression, then `P` holds on a subprogression of every progression. -/
theorem holdsOnSubprogressions_of_forall {P : (Fin r → ℤ) → Prop}
    (hP : ∀ a : ℕ, 1 ≤ a → ∀ b : Fin r → ℤ,
      HoldsOnProgression fun t ↦ P fun i ↦ b i + a * t i) :
    HoldsOnSubprogressions P := by
  intro a ha b
  obtain ⟨a₁, ha₁, b₁, h⟩ := hP a ha b
  refine ⟨a * a₁, Nat.mul_le_mul ha ha₁, dvd_mul_right _ _, fun i ↦ b i + a * b₁ i,
    fun i ↦ by simp [Int.ModEq], fun t ht ↦ ?_⟩
  choose k hk using fun i ↦ Int.modEq_iff_dvd.1 (ht i)
  have ht' : t = fun i ↦ b i + a * (b₁ i - a₁ * k i) := by
    ext i
    push_cast at hk
    linear_combination (-1 : ℤ) * hk i
  rw [ht']
  exact h _ fun i ↦ by simp [Int.ModEq]

end Progression

end POLY

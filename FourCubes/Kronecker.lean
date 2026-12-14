/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
The substitution lemmas are from Tau Ceti. The separating weight below is
proved directly with positional notation for this finite-variable application.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finsupp.Weight

@[expose] public section

open scoped BigOperators

namespace Finsupp

private theorem positionalWeight_inj (b : ℕ) {n : ℕ} {x y : Fin n → ℕ}
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (h : (∑ i : Fin n, b ^ i.val * x i) = ∑ i : Fin n, b ^ i.val * y i) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim x y
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
      pow_succ', mul_assoc, ← Finset.mul_sum] at h
    have hz := congrArg (fun t => t % b) h
    have hxy : x 0 = y 0 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0),
        Nat.mod_eq_of_lt (hy 0)] using hz
    rw [hxy] at h
    have ht := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (hx 0)) (Nat.add_left_cancel h)
    have he := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ) ht
    funext i
    exact Fin.cases hxy (congrFun he) i

theorem exists_injOn_weight {n : ℕ} (T : Finset (Fin n →₀ ℕ)) :
    ∃ e : Fin n → ℕ, Set.InjOn (weight e) (T : Set (Fin n →₀ ℕ)) := by
  classical
  let B := T.sup (fun d => Finset.univ.sup fun i => d i) + 1
  refine ⟨fun i => B ^ i.val, fun d hd a ha h => ?_⟩
  have hlt (p : Fin n →₀ ℕ) (hp : p ∈ T) (i : Fin n) : p i < B := by
    have hi : p i ≤ Finset.univ.sup (fun j => p j) := Finset.le_sup (Finset.mem_univ i)
    have ht : Finset.univ.sup (fun j => p j) ≤ T.sup (fun q => Finset.univ.sup fun j => q j) :=
      Finset.le_sup (f := fun q : Fin n →₀ ℕ => Finset.univ.sup fun j => q j) hp
    exact lt_of_le_of_lt (hi.trans ht) (Nat.lt_succ_self _)
  have he := positionalWeight_inj B (hlt d hd) (hlt a ha) (by
    simp only [weight_apply, smul_eq_mul] at h
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)] at h
    simpa only [mul_comm] using h)
  exact Finsupp.ext (congrFun he)

end Finsupp

namespace MvPolynomial

open Finsupp

variable {R σ : Type*} [CommSemiring R]

private theorem aeval_X_pow_left_monomial (c : σ → ℕ) (m : σ →₀ ℕ) (r : R) :
    aeval (fun i ↦ (Polynomial.X : Polynomial R) ^ c i) (monomial m r) =
      Polynomial.monomial (weight c m) r := by
  rw [aeval_monomial, Polynomial.algebraMap_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  simp only [Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, weight_apply, Finsupp.sum,
    smul_eq_mul, mul_comm]

theorem coeff_aeval_X_pow_weight {e : σ → ℕ} {T : Set (σ →₀ ℕ)} (he : Set.InjOn (weight e) T)
    {f : MvPolynomial σ R} (hf : ↑f.support ⊆ T) {μ : σ →₀ ℕ} (hμ : μ ∈ T) :
    (aeval (fun s ↦ (Polynomial.X : Polynomial R) ^ e s) f).coeff (weight e μ) = f.coeff μ := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, aeval_X_pow_left_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single μ (fun ν hν hne ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (he (hf hν) hμ h) hne) fun h ↦ by simp [notMem_support_iff.mp h]]
  simp

end MvPolynomial

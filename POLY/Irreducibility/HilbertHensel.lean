/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.RingTheory.Ideal.IsPrimary

/-!
# Hensel lifting along a parameter

Algebraic tools for the `𝔭`-adic proof of Hilbert's irreducibility theorem
(`POLY.Irreducibility.HilbertIntegral`).

Let `O` be a commutative ring, `𝔭` a maximal ideal of `O`, `G(t, y) ∈ O[t][y]`, and `r` a simple
root of `G(t₁, y)` modulo `𝔭`. Newton's iteration in the ring `O[u]` with respect to the ideal
`(𝔭, u)` produces a polynomial `B(u)` with `G(t₁ + u, B(u)) ≡ 0` modulo `(𝔭, u)^K`. For
`q ∈ 𝔭` and `s ∈ O` the root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` is therefore congruent
modulo `𝔭^K` to `B(q s) ≡ ∑_{k < K} b_k q^k s^k`, a polynomial of degree less than `K` in `s`.
A matrix whose last column is congruent modulo an ideal to a combination of the other columns
has its determinant in that ideal.

## Main results

* `POLY.Polynomial.exists_sub_mem_and_eval_mem_pow`: Newton's iteration modulo powers of an
  ideal.
* `POLY.Polynomial.sub_mem_pow_of_eval_mem_pow`: uniqueness of a simple root modulo `𝔭^n`.
* `POLY.Polynomial.exists_forall_eval_mem_pow`: Newton's iteration along a parameter.
* `POLY.Polynomial.exists_forall_sub_sum_mem_pow`: the roots of `G(t₁ + q s, y)` in the residue
  class of a simple root of `G(t₁, y)` modulo `𝔭` are congruent modulo `𝔭^K` to the values of a
  polynomial of degree less than `K` in `s`.
* `POLY.Matrix.det_mem_of_forall_sub_sum_mem`: the determinant criterion.
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace POLY

namespace Polynomial

/-- **Newton's iteration** modulo powers of an ideal: if `f(b₀) ∈ J` and `w f'(b₀) ≡ 1` modulo
`J`, then for every `j` there is `b ≡ b₀ (mod J)` with `f(b) ∈ J^(j+1)`. -/
theorem exists_sub_mem_and_eval_mem_pow {S : Type*} [CommRing S] {J : Ideal S} {f : S[X]}
    {b₀ w : S} (hf : f.eval b₀ ∈ J) (hw : 1 - w * f.derivative.eval b₀ ∈ J) (j : ℕ) :
    ∃ b, b - b₀ ∈ J ∧ f.eval b ∈ J ^ (j + 1) := by
  induction j with
  | zero => exact ⟨b₀, by simp, by simpa using hf⟩
  | succ j ih =>
    obtain ⟨b, hb, hfb⟩ := ih
    set E := f.eval b
    have hE : E ∈ J := Ideal.pow_le_self j.succ_ne_zero hfb
    obtain ⟨k, hk⟩ := binomExpansion f b (-(w * E))
    refine ⟨b + -(w * E), ?_, ?_⟩
    · have : b + -(w * E) - b₀ = (b - b₀) - w * E := by ring
      rw [this]
      exact J.sub_mem hb (J.mul_mem_left _ hE)
    · obtain ⟨z, hz⟩ := sub_dvd_eval_sub b b₀ (derivative f)
      have h1 : 1 - w * f.derivative.eval b ∈ J := by
        have : 1 - w * f.derivative.eval b =
            (1 - w * f.derivative.eval b₀) - w * ((b - b₀) * z) := by
          rw [← hz]
          ring
        rw [this]
        exact J.sub_mem hw (J.mul_mem_left _ (J.mul_mem_right _ hb))
      have : f.eval (b + -(w * E)) = E * (1 - w * f.derivative.eval b) + k * w ^ 2 * E ^ 2 := by
        rw [hk]
        ring
      rw [this]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ]
        exact Ideal.mul_mem_mul hfb h1
      · have hj : j + 1 + 1 ≤ (j + 1) * 2 := by omega
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hj ?_)
        rw [pow_mul]
        exact Ideal.pow_mem_pow hfb 2

/-- **Uniqueness of a simple root modulo `𝔭^n`**: if `a ≡ b (mod 𝔭)`, both `f(a)` and `f(b)` lie
in `𝔭^n`, and `f'(b) ∉ 𝔭`, then `a ≡ b (mod 𝔭^n)`. -/
theorem sub_mem_pow_of_eval_mem_pow {R : Type*} [CommRing R] {P : Ideal R} [P.IsMaximal]
    {f : R[X]} {a b : R} {n : ℕ} (hab : a - b ∈ P) (ha : f.eval a ∈ P ^ n)
    (hb : f.eval b ∈ P ^ n) (hd : f.derivative.eval b ∉ P) : a - b ∈ P ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨k, hk⟩ := binomExpansion f b (a - b)
  have hrad : (P ^ n).radical = P := by
    rw [Ideal.radical_pow P hn.ne', (inferInstance : P.IsPrime).radical]
  have hprim : (P ^ n).IsPrimary := by
    refine Ideal.isPrimary_of_isMaximal_radical ?_
    rw [hrad]
    infer_instance
  have hmul : (a - b) * (f.derivative.eval b + k * (a - b)) ∈ P ^ n := by
    have : (a - b) * (f.derivative.eval b + k * (a - b)) = f.eval a - f.eval b := by
      rw [show a = b + (a - b) by ring, hk]
      ring
    rw [this]
    exact Ideal.sub_mem _ ha hb
  rcases (Ideal.isPrimary_iff.1 hprim).2 hmul with h | h
  · exact h
  · rw [hrad] at h
    exact absurd ((P.add_mem_iff_left (P.mul_mem_left _ hab)).1 h) hd

/-- A ring homomorphism commutes with evaluation of polynomials. -/
private theorem map_eval_eq {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (p : A[X])
    (x : A) : φ (p.eval x) = (p.map φ).eval (φ x) := by
  rw [eval_map, eval₂_hom]

/-- The value at `q s` of a polynomial `B`, modulo `P^K` for `q ∈ P`, is a polynomial of degree
less than `K` in `s`. -/
private theorem eval_mul_sub_sum_mem_pow {O : Type*} [CommRing O] {P : Ideal O} {q : O}
    (hq : q ∈ P) (B : O[X]) (K : ℕ) (s : O) :
    B.eval (q * s) - ∑ k ∈ Finset.range K, B.coeff k * q ^ k * s ^ k ∈ P ^ K := by
  have hN : B.natDegree < B.natDegree + 1 + K := by omega
  rw [eval_eq_sum_range' hN, ← Finset.sum_range_add_sum_Ico _ (show K ≤ B.natDegree + 1 + K by
    omega)]
  have : ∑ k ∈ Finset.range K, B.coeff k * (q * s) ^ k =
      ∑ k ∈ Finset.range K, B.coeff k * q ^ k * s ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [this, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  have hk : K ≤ k := (Finset.mem_Ico.1 hk).1
  rw [mul_pow, mul_left_comm]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow hq k))

/-- Evaluation at `t₁ + q s` agrees with evaluation at `t₁` modulo an ideal containing `q`. -/
theorem map_map_evalRingHom_add_mul {R : Type*} [CommRing R] {P : Ideal R} {q : R} (hq : q ∈ P)
    (G : R[X][X]) (t₁ s : R) :
    (G.map (evalRingHom (t₁ + q * s))).map (Ideal.Quotient.mk P) =
      (G.map (evalRingHom t₁)).map (Ideal.Quotient.mk P) := by
  rw [map_map, map_map]
  congr 1
  refine _root_.Polynomial.ringHom_ext (fun a ↦ by simp) ?_
  simp only [RingHom.comp_apply, coe_evalRingHom, eval_X]
  rw [Ideal.Quotient.eq, add_sub_cancel_left]
  exact P.mul_mem_right s hq

/-- **Newton's iteration along a parameter.** If `r` is a simple root of `G(t₁, y)` modulo a
maximal ideal `𝔭` and `q ∈ 𝔭`, there is a polynomial `B` with `B(q s) ≡ r (mod 𝔭)` and
`G(t₁ + q s, B(q s)) ∈ 𝔭^K` for all `s`. -/
theorem exists_forall_eval_mem_pow {O : Type*} [CommRing O] {P : Ideal O} [P.IsMaximal]
    (G : O[X][X]) {t₁ q r : O} (hq : q ∈ P) (hr : (G.map (evalRingHom t₁)).eval r ∈ P)
    (hr' : (G.derivative.map (evalRingHom t₁)).eval r ∉ P) (K : ℕ) :
    ∃ B : O[X], ∀ s : O, B.eval (q * s) - r ∈ P ∧
      (G.map (evalRingHom (t₁ + q * s))).eval (B.eval (q * s)) ∈ P ^ K := by
  set π := Ideal.Quotient.mk P
  set τ : O[X] →+* O[X] := eval₂RingHom C (X + C t₁)
  set χ : O[X] →+* O ⧸ P := π.comp (evalRingHom 0)
  set J := RingHom.ker χ
  have hχτ : χ.comp τ = π.comp (evalRingHom t₁) := by
    refine _root_.Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;> simp [χ, τ]
  have key : ∀ (F : O[X][X]) (b : O[X]),
      χ ((F.map τ).eval b) = π ((F.map (evalRingHom t₁)).eval (b.eval 0)) := fun F b ↦ by
    rw [map_eval_eq, map_map, hχτ, ← map_map, map_eval_eq π]
    rfl
  let := Ideal.Quotient.field P
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, π w₀ = (π ((G.derivative.map (evalRingHom t₁)).eval r))⁻¹ :=
    Ideal.Quotient.mk_surjective _
  have hu : π ((G.derivative.map (evalRingHom t₁)).eval r) ≠ 0 :=
    fun h ↦ hr' (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨B, hB, hHB⟩ := POLY.Polynomial.exists_sub_mem_and_eval_mem_pow (J := J)
    (f := G.map τ) (b₀ := C r) (w := C w₀)
    (by rw [RingHom.mem_ker, key]; simpa using Ideal.Quotient.eq_zero_iff_mem.2 hr)
    (by
      rw [RingHom.mem_ker, map_sub, map_one, map_mul, derivative_map, key]
      simp only [χ, RingHom.comp_apply, coe_evalRingHom, eval_C]
      rw [hw₀, inv_mul_cancel₀ hu, sub_self]) K
  refine ⟨B, fun s ↦ ?_⟩
  set ε := evalRingHom (q * s)
  have hπε : π.comp ε = χ := by
    refine _root_.Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp [χ, ε]
    · simpa [χ, ε] using Ideal.Quotient.eq_zero_iff_mem.2 (P.mul_mem_right s hq)
  have hετ : ε.comp τ = evalRingHom (t₁ + q * s) := by
    refine _root_.Polynomial.ringHom_ext (fun a ↦ ?_) ?_ <;> simp [ε, τ, add_comm]
  have hJ : Ideal.map ε J ≤ P := Ideal.map_le_iff_le_comap.2 fun f hf ↦ by
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply, hπε]
    exact hf
  refine ⟨by simpa [ε] using hJ (Ideal.mem_map_of_mem ε hB), ?_⟩
  have hεB : ε ((G.map τ).eval B) = (G.map (evalRingHom (t₁ + q * s))).eval (B.eval (q * s)) := by
    rw [map_eval_eq, map_map, hετ]
    rfl
  rw [← hεB]
  exact Ideal.pow_le_pow_right K.le_succ ((Ideal.map_pow ε J (K + 1) ▸
    Ideal.pow_right_mono hJ (K + 1)) (Ideal.mem_map_of_mem ε hHB))

/-- **Hensel lifting along a parameter.** Let `𝔭` be a maximal ideal of `O`, `G ∈ O[t][y]`, and
`r` a simple root of `G(t₁, y)` modulo `𝔭`. For `q ∈ 𝔭` and every `K` there are `c₀, …, c_{K-1}`
such that every root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` satisfies
`μ ≡ ∑_{k < K} c_k s^k (mod 𝔭^K)`. -/
theorem exists_forall_sub_sum_mem_pow {O : Type*} [CommRing O] {P : Ideal O} [P.IsMaximal]
    (G : O[X][X]) {t₁ q r : O} (hq : q ∈ P) (hr : (G.map (evalRingHom t₁)).eval r ∈ P)
    (hr' : (G.derivative.map (evalRingHom t₁)).eval r ∉ P) (K : ℕ) :
    ∃ c : ℕ → O, ∀ s μ : O, μ - r ∈ P → (G.map (evalRingHom (t₁ + q * s))).eval μ = 0 →
      μ - ∑ k ∈ Finset.range K, c k * s ^ k ∈ P ^ K := by
  obtain ⟨B, hB⟩ := exists_forall_eval_mem_pow G hq hr hr' K
  refine ⟨fun k ↦ B.coeff k * q ^ k, fun s μ hμ hroot ↦ ?_⟩
  obtain ⟨hb, hHB⟩ := hB s
  set π := Ideal.Quotient.mk P
  have hd : (G.map (evalRingHom (t₁ + q * s))).derivative.eval (B.eval (q * s)) ∉ P := by
    rw [derivative_map, ← Ideal.Quotient.eq_zero_iff_mem, map_eval_eq,
      map_map_evalRingHom_add_mul hq, Ideal.Quotient.eq.2 hb, ← map_eval_eq]
    exact fun h ↦ hr' (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have h := POLY.Polynomial.sub_mem_pow_of_eval_mem_pow (n := K)
    (by simpa using P.sub_mem hμ hb) (by rw [hroot]; exact Ideal.zero_mem _) hHB hd
  have := Ideal.add_mem _ h (eval_mul_sub_sum_mem_pow hq B K s)
  rwa [sub_add_sub_cancel] at this

end Polynomial

namespace Matrix

/-- **The determinant criterion.** If the last column of a square matrix is congruent modulo an
ideal `I` to a linear combination of the other columns, then its determinant lies in `I`. -/
theorem det_mem_of_forall_sub_sum_mem {A : Type*} [CommRing A] {I : Ideal A} {n : ℕ}
    (M : _root_.Matrix (Fin (n + 1)) (Fin (n + 1)) A) (c : Fin n → A)
    (h : ∀ i, M i (Fin.last n) - ∑ j, c j * M i j.castSucc ∈ I) : M.det ∈ I := by
  set π := Ideal.Quotient.mk I
  set M' := M.map π
  set v : Fin (n + 1) → A ⧸ I := Fin.snoc (fun j ↦ π (c j)) (-1)
  have hv : M' *ᵥ v = 0 := by
    funext i
    have := Ideal.Quotient.eq_zero_iff_mem.2 (h i)
    simp only [map_sub, map_sum, map_mul] at this
    simp only [M', v, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, _root_.Matrix.map_apply, Pi.zero_apply]
    rw [← neg_eq_zero, ← this]
    simp only [mul_comm]
    ring
  have hdet : M'.det • v = 0 := by
    rw [← _root_.Matrix.one_mulVec v, ← _root_.Matrix.smul_mulVec, ← _root_.Matrix.adjugate_mul,
      ← _root_.Matrix.mulVec_mulVec, hv, _root_.Matrix.mulVec_zero]
  have := congrFun hdet (Fin.last n)
  simp only [v, Pi.smul_apply, Fin.snoc_last, smul_eq_mul, mul_neg, mul_one, neg_eq_zero,
    Pi.zero_apply] at this
  rw [show M'.det = π M.det from (RingHom.map_det π M).symm] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end Matrix

end POLY

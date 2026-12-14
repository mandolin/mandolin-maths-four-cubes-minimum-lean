/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/
module

public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import POLY.Irreducibility.HilbertHensel

public import POLY.Irreducibility.HilbertResolvent

public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Hilbert's irreducibility theorem: the `𝔭`-adic argument

Let `K` be a number field with ring of integers `𝓞 K`, and let `G ∈ 𝓞 K[t][y]` be monic in `y`,
separable over `K(t)`, without a root in `K[t]`. Then some specialization `G(n, y)`, `n ∈ ℤ`, has
no root in `𝓞 K`. Together with the resolvent reduction
(`POLY.Polynomial.exists_monic_separable_resolvent`) this gives Hilbert's irreducibility theorem
for one specialization: a monic irreducible `F ∈ K[t][x]` has an irreducible specialization
`F(t₀, x)` at some integer `t₀`. The rest of Hilbert's theorem (arithmetic progressions, several
parameters and variables) is derived from this in `POLY.Irreducibility.Hilbert`.

The proof is a `𝔭`-adic variant of Dörge's argument (Prasolov, pp. 65–68). Choose `t₁ ∈ ℤ` at
which the resultant of `G` and `∂G/∂y` does not vanish, and a prime `𝔭` of large norm `q` not
dividing its value. Suppose that `G(t₁ + q s, y)` has a root `μ_s ∈ 𝓞 K` for every `s < L`.
Modulo `𝔭` the root `μ_s` is a simple root of `G(t₁, y)`; by the pigeonhole principle many `s`
share the residue class. Within a class, Hensel lifting along the parameter
(`POLY.Polynomial.exists_forall_sub_sum_mem_pow`) gives `μ_s ≡ c(s) (mod 𝔭^m)` for a polynomial
`c` of degree less than `m`. Hence for any `m + 1` points of the class the determinant `Δ` of the
matrix with rows `(1, s, …, s^(m-1), μ_s)` lies in `𝔭^m`, so its norm is divisible by `q^m`,
while the house of `Δ` is `O(q^D)` with `D` independent of `q`. For `m > [K : ℚ] D` and `q`
large this forces `Δ = 0`: all points of the class lie on one polynomial `P` of degree less than
`m`, and then `G(t, P((t - t₁)/q))` has more roots than its degree, so `P((t - t₁)/q)` is a root
of `G` in `K[t]`.

## Main results

* `POLY.house_det_le`: the house of a determinant with bounded columns.
* `POLY.house_le_of_monic_of_eval_eq_zero`: Cauchy's bound for the house of a root.
* `POLY.exists_isMaximal_notMem_lt_absNorm`: maximal ideals of large norm avoiding an element.
* `POLY.det_eq_zero_of_sub_sum_mem_pow`: the vanishing of the determinant `Δ`.
* `POLY.exists_degree_lt_forall_eval_eq`: the points of one residue class lie on one polynomial.
* `POLY.Polynomial.exists_forall_eval_ne_zero`: the root version stated above.
* `POLY.Polynomial.exists_map_eq_scaleRoots`: clearing denominators of a monic polynomial.
* `POLY.Polynomial.exists_irreducible_map_evalRingHom`: Hilbert's irreducibility theorem for one
  specialization.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.4.1, p. 65, with Dörge's proof on
  pp. 65–68 (the archimedean form of the argument: divided differences of a branch of the
  algebraic function at integer points).
* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the resolvent reduction).
-/

@[expose] public section

open Polynomial NumberField

namespace POLY

namespace Polynomial

/-- If the matrix with rows `(1, x_i, …, x_i^(m-1), y_i)`, `i = 0, …, m`, at distinct nodes
`x_i` is singular, then the points `(x_i, y_i)` lie on the graph of a polynomial of degree less
than `m`. -/
theorem exists_degree_lt_eval_eq_of_det_eq_zero {F : Type*} [Field F] {m : ℕ}
    {x : Fin (m + 1) → F} (hx : Function.Injective x) (y : Fin (m + 1) → F)
    (h : (Matrix.of fun i j ↦ (Fin.snoc (α := fun _ ↦ F) (fun j' : Fin m ↦ x i ^ (j' : ℕ))
      (y i) j : F)).det = 0) :
    ∃ P : F[X], P.degree < m ∧ ∀ i, P.eval (x i) = y i := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  set W : F[X] := ∑ j : Fin m, C (v j.castSucc) * X ^ (j : ℕ)
  have hW : W.degree < m := degree_sum_fin_lt _
  have hrow : ∀ i, W.eval (x i) + y i * v (Fin.last m) = 0 := fun i ↦ by
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.of_apply,
      Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply] at this
    rw [← this]
    simp only [W, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact congrArg₂ _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _) rfl
  by_cases hl : v (Fin.last m) = 0
  · refine absurd ?_ hv0
    have hW0 : W = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero W hx
      (fun i ↦ by simpa [hl] using hrow i)
      (by simpa using Nat.lt_succ_of_le (natDegree_le_of_degree_le hW.le))
    funext j
    refine Fin.lastCases hl (fun j ↦ ?_) j
    have := congrArg (·.coeff j) hW0
    simpa [W, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · refine ⟨C (-(v (Fin.last m))⁻¹) * W, (degree_C_mul (by simpa using hl)).trans_lt hW,
      fun i ↦ ?_⟩
    rw [eval_mul, eval_C, eq_neg_of_add_eq_zero_left (hrow i)]
    field_simp

/-- A degree bound for the value of a polynomial over `R[X]` at a polynomial. -/
private theorem natDegree_eval_le {R : Type*} [CommRing R] (G : R[X][X]) (P : R[X]) {D m : ℕ}
    (hD : ∀ i, (G.coeff i).natDegree ≤ D) (hP : P.natDegree ≤ m) :
    (G.eval P).natDegree ≤ D + G.natDegree * m := by
  rw [eval_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hi : i ≤ G.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine natDegree_mul_le.trans (add_le_add (hD i) ?_)
  exact natDegree_pow_le.trans ((Nat.mul_le_mul hi hP))

/-- A resultant certificate for separability: a monic `G` of positive degree that is separable
after a ring homomorphism to a field of characteristic zero satisfies `G U + G' V = ρ` for some
`U`, `V` and a nonzero constant `ρ`. -/
private theorem exists_mul_add_mul_eq_C {R F : Type*} [CommRing R] [Field F] [CharZero F]
    (φ : R →+* F) {G : R[X]} (hm : G.Monic) (hd : G.natDegree ≠ 0) (hsep : (G.map φ).Separable) :
    ∃ ρ : R, ρ ≠ 0 ∧ ∃ U V : R[X], G * U + derivative G * V = C ρ := by
  obtain ⟨U, V, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G)
    (m := G.natDegree) (n := G.natDegree - 1) le_rfl (natDegree_derivative_le G) (Or.inl hd)
  refine ⟨_, fun h0 ↦ ?_, U, V, h⟩
  have h1 := resultant_map_map G (derivative G) G.natDegree (G.natDegree - 1) φ
  rw [h0, map_zero, ← derivative_map] at h1
  have hdeg : (G.map φ).natDegree = G.natDegree := hm.natDegree_map φ
  have h2 := resultant_ne_zero (G.map φ) (derivative (G.map φ)) hsep
  rw [natDegree_derivative, hdeg] at h2
  exact h2 h1

end Polynomial

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The house is submultiplicative over finite products. -/
private theorem house_finsetProd_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := K) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (house_nonneg _))

/-- The house of `±x` is the house of `x`. -/
private theorem house_units_zsmul (u : ℤˣ) (x : K) : house (u • x) = house x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul]
    simp [house]

/-- **Bound for the house of a determinant** in terms of bounds `b j` for the houses of the
entries of the columns `j`. -/
theorem house_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) (b : n → ℝ)
    (hb : ∀ i j, house (M i j) ≤ b j) :
    house M.det ≤ (Fintype.card n).factorial * ∏ j, b j := by
  rw [Matrix.det_apply]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ σ : Equiv.Perm n, house (Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, ∏ j, b j := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [house_units_zsmul]
        exact (house_finsetProd_le _ _).trans
          (Finset.prod_le_prod₀ (fun _ _ ↦ house_nonneg _) fun j _ ↦ hb _ _)
    _ = _ := by simp [Fintype.card_perm]

/-- The absolute value of the norm of an algebraic number is at most its house to the power of
the degree. -/
theorem abs_norm_le_house_pow (x : K) :
    |(Algebra.norm ℚ x : ℝ)| ≤ house x ^ Module.finrank ℚ K := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow x σ
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  calc |(Algebra.norm ℚ x : ℝ)| = ‖Algebra.norm ℚ x‖ := by
        rw [← Real.norm_eq_abs, Rat.norm_cast_real]
    _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right (norm_embedding_le_house x σ)
      (pow_nonneg (house_nonneg _) _))

/-- A bound for the house from bounds for all conjugates. -/
private theorem house_le_of_forall_norm_le {x : K} {c : ℝ} (h : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ c) :
    house x ≤ c := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ : K →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hσ]
  exact h σ

/-- **Cauchy's bound for the house of a root**: a root of a monic polynomial whose lower
coefficients have house at most `M` has house at most `M + 1`. -/
theorem house_le_of_monic_of_eval_eq_zero {p : K[X]} (hp : p.Monic) {z : K} (hz : p.eval z = 0)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i < p.natDegree, house (p.coeff i) ≤ M) :
    house z ≤ M + 1 := by
  lift M to NNReal using hM0
  refine house_le_of_forall_norm_le fun σ ↦ ?_
  have hp' : (p.map σ).Monic := hp.map σ
  have hroot : (p.map σ).IsRoot (σ z) := by
    rw [IsRoot, eval_map, eval₂_hom, hz, map_zero]
  have h := IsRoot.norm_lt_cauchyBound hp'.ne_zero hroot
  have hc : cauchyBound (p.map σ) ≤ M + 1 := by
    rw [cauchyBound, hp'.leadingCoeff, nnnorm_one, div_one, natDegree_map]
    gcongr
    refine Finset.sup_le fun i hi ↦ ?_
    rw [coeff_map, ← NNReal.coe_le_coe, coe_nnnorm]
    exact (norm_embedding_le_house _ σ).trans (hM i (Finset.mem_range.1 hi))
  have := (h.trans_le hc).le
  rw [← NNReal.coe_le_coe, coe_nnnorm] at this
  simpa using this

/-- A nonzero element of `𝔭^m` has norm at least `N(𝔭)^m` in absolute value. -/
theorem absNorm_pow_le_abs_norm {P : Ideal (𝓞 K)} {m : ℕ} {x : 𝓞 K} (hx : x ∈ P ^ m)
    (hx0 : x ≠ 0) : (Ideal.absNorm P : ℝ) ^ m ≤ |(Algebra.norm ℚ (x : K) : ℝ)| := by
  have hdvd : Ideal.absNorm (P ^ m) ∣ Ideal.absNorm (Ideal.span {x}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hx)
  rw [map_pow, Ideal.absNorm_span_singleton] at hdvd
  have hne : (Algebra.norm ℤ x).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact (Algebra.norm_ne_zero_iff).2 hx0
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  rw [← Algebra.coe_norm_int]
  have h2 : ((Algebra.norm ℤ x).natAbs : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  calc (Ideal.absNorm P : ℝ) ^ m = ((Ideal.absNorm P ^ m : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (Algebra.norm ℤ x).natAbs := by exact_mod_cast this
    _ = _ := by rw [h2]; push_cast; rfl

/-- There are maximal ideals of `𝓞 K` of arbitrarily large norm not containing a given nonzero
element. -/
theorem exists_isMaximal_notMem_lt_absNorm {c : 𝓞 K} (hc : c ≠ 0) (Q : ℝ) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ c ∉ P ∧ Q < Ideal.absNorm P := by
  have hN : (Algebra.norm ℤ c).natAbs ≠ 0 := Int.natAbs_ne_zero.2 ((Algebra.norm_ne_zero_iff).2 hc)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max ⌈Q⌉₊ (Algebra.norm ℤ c).natAbs + 1)
  set e := Module.finrank ℤ (𝓞 K)
  have he : 0 < e := Module.finrank_pos
  have hspan : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ e := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)),
      Algebra.norm_algebraMap]
    simp [e, Int.natAbs_pow]
  have hne : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := fun h ↦ by
    rw [h, Ideal.absNorm_top] at hspan
    exact (Nat.one_lt_pow he.ne' hp.one_lt).ne hspan
  obtain ⟨P, hPm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 (hspan ▸ Ideal.absNorm_dvd_absNorm_of_le hle)
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hPm.ne_top (Ideal.absNorm_eq_one_iff.1 (by simpa using hi))
  have hpP : p ≤ Ideal.absNorm P := hi ▸ Nat.le_self_pow hi0 p
  refine ⟨P, hPm, fun hcP ↦ ?_, ?_⟩
  · have hdvd : Ideal.absNorm P ∣ (Algebra.norm ℤ c).natAbs := by
      rw [← Ideal.absNorm_span_singleton]
      exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hcP)
    have : p ≤ (Algebra.norm ℤ c).natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hN)
      ((hi ▸ dvd_pow_self p hi0).trans hdvd)
    omega
  · calc Q ≤ ⌈Q⌉₊ := Nat.le_ceil Q
      _ < Ideal.absNorm P := by exact_mod_cast (by omega : ⌈Q⌉₊ < Ideal.absNorm P)

/-- **The house of a root of a specialization.** If `G ∈ 𝓞 K[t][y]` is monic in `y` with
coefficients of degree at most `D` in `t`, then a root `μ` of `G(n, y)` has house at most
`A (|n| + 1)^D + 1`, where `A` is the sum of the houses of the coefficients of `G`. -/
theorem house_le_of_eval_map_evalRingHom_eq_zero {G : (𝓞 K)[X][X]} (hm : G.Monic) {D : ℕ}
    (hD : ∀ i, (G.coeff i).natDegree ≤ D) (n : ℤ) {μ : 𝓞 K}
    (hμ : (G.map (evalRingHom (n : 𝓞 K))).eval μ = 0) :
    house (algebraMap (𝓞 K) K μ) ≤ (∑ i ∈ Finset.range G.natDegree, ∑ j ∈ Finset.range (D + 1),
      house (algebraMap (𝓞 K) K ((G.coeff i).coeff j))) * (|(n : ℝ)| + 1) ^ D + 1 := by
  set A := ∑ i ∈ Finset.range G.natDegree, ∑ j ∈ Finset.range (D + 1),
      house (algebraMap (𝓞 K) K ((G.coeff i).coeff j))
  set p : K[X] := (G.map (evalRingHom (n : 𝓞 K))).map (algebraMap (𝓞 K) K)
  have hp : p.Monic := (hm.map _).map _
  have hpd : p.natDegree = G.natDegree := by
    rw [(hm.map _).natDegree_map, hm.natDegree_map]
  have hz : p.eval (algebraMap (𝓞 K) K μ) = 0 := by
    rw [eval_map, eval₂_hom, hμ, map_zero]
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| + 1 := le_add_of_nonneg_left (abs_nonneg _)
  refine house_le_of_monic_of_eval_eq_zero hp hz
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ house_nonneg _)
      (pow_nonneg (by positivity) _)) fun i hi ↦ ?_
  rw [hpd] at hi
  have hcoeff : p.coeff i = ∑ j ∈ Finset.range (D + 1),
      algebraMap (𝓞 K) K ((G.coeff i).coeff j) * (n : K) ^ j := by
    rw [coeff_map, coeff_map, coe_evalRingHom,
      eval_eq_sum_range' (Nat.lt_succ_of_le (hD i)), map_sum]
    simp
  rw [hcoeff]
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ j ∈ Finset.range (D + 1), house (algebraMap (𝓞 K) K ((G.coeff i).coeff j) * (n : K) ^ j)
      ≤ ∑ j ∈ Finset.range (D + 1),
          house (algebraMap (𝓞 K) K ((G.coeff i).coeff j)) * (|(n : ℝ)| + 1) ^ D := by
        refine Finset.sum_le_sum fun j hj ↦ (house_mul_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (house_nonneg _)
        rw [← Int.cast_pow, house_intCast, Int.cast_abs, Int.cast_pow, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith) j).trans
          (pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    _ = (∑ j ∈ Finset.range (D + 1), house (algebraMap (𝓞 K) K ((G.coeff i).coeff j))) *
          (|(n : ℝ)| + 1) ^ D := (Finset.sum_mul _ _ _).symm
    _ ≤ A * (|(n : ℝ)| + 1) ^ D := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _)
        exact Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.range (D + 1),
          house (algebraMap (𝓞 K) K ((G.coeff i).coeff j)))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ house_nonneg _) (Finset.mem_range.2 hi)

/-- **The vanishing of the determinant.** Let `x₀, …, x_m < L` be natural numbers and
`y₀, …, y_m ∈ 𝓞 K` with `y_i ≡ ∑_{j < m} c_j x_i^j (mod 𝔭^m)` and house at most `M`. If
`((m + 1)! L^(m²) M)^[K : ℚ] < N(𝔭)^m`, then the matrix with rows `(1, x_i, …, x_i^(m-1), y_i)`
is singular. -/
theorem det_eq_zero_of_sub_sum_mem_pow {P : Ideal (𝓞 K)} {m L : ℕ} (x : Fin (m + 1) → ℕ)
    (hx : ∀ i, x i < L) (y : Fin (m + 1) → 𝓞 K) (c : Fin m → 𝓞 K)
    (hc : ∀ i, y i - ∑ j, c j * (x i : 𝓞 K) ^ (j : ℕ) ∈ P ^ m) {M : ℝ}
    (hy : ∀ i, house (algebraMap (𝓞 K) K (y i)) ≤ M)
    (hlt : ((m + 1).factorial * ((L : ℝ) ^ m) ^ m * M) ^ Module.finrank ℚ K <
      (Ideal.absNorm P : ℝ) ^ m) :
    (Matrix.of fun i j ↦ (Fin.snoc (α := fun _ ↦ 𝓞 K) (fun j' : Fin m ↦ (x i : 𝓞 K) ^ (j' : ℕ))
      (y i) j : 𝓞 K)).det = 0 := by
  set Mx := Matrix.of fun i j ↦ (Fin.snoc (α := fun _ ↦ 𝓞 K)
    (fun j' : Fin m ↦ (x i : 𝓞 K) ^ (j' : ℕ)) (y i) j : 𝓞 K)
  by_contra h0
  have hmem : Mx.det ∈ P ^ m := POLY.Matrix.det_mem_of_forall_sub_sum_mem Mx c fun i ↦ by
    simpa [Mx] using hc i
  have hge := absNorm_pow_le_abs_norm hmem h0
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 fun h ↦ by simpa [h] using hx 0
  have hhouse : house (algebraMap (𝓞 K) K Mx.det) ≤
      (m + 1).factorial * (((L : ℝ) ^ m) ^ m * M) := by
    rw [RingHom.map_det]
    have := house_det_le ((algebraMap (𝓞 K) K).mapMatrix Mx)
      (Fin.snoc (α := fun _ ↦ ℝ) (fun _ ↦ (L : ℝ) ^ m) M) fun i j ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simpa [Mx] using hy i
        · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mx, Matrix.of_apply,
            Fin.snoc_castSucc, map_pow, map_natCast]
          rw [← Nat.cast_pow, ← Int.cast_natCast, house_intCast, Int.cast_abs, Int.cast_natCast,
            abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow]
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hx i).le) _).trans
            (pow_le_pow_right₀ (by exact_mod_cast hL) j.2.le)
    simpa [Fin.prod_univ_castSucc] using this
  have hM : 0 ≤ M := (house_nonneg _).trans (hy 0)
  have := (abs_norm_le_house_pow (algebraMap (𝓞 K) K Mx.det)).trans
    (pow_le_pow_left₀ (house_nonneg _) hhouse _)
  rw [← mul_assoc] at this
  exact absurd (hge.trans this) (not_le.2 hlt)

/-- The step of `POLY.exists_degree_lt_forall_eval_eq`: for `T ⊆ S` with `m` elements and
`s' ∈ S \ T`, the `m + 1` points over `T ∪ {s'}` lie on a polynomial of degree less than `m`. -/
private theorem exists_degree_lt_eval_eq_of_notMem {P : Ideal (𝓞 K)} {m L : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s < L) (ν : ℕ → 𝓞 K) (c : ℕ → 𝓞 K)
    (hc : ∀ s ∈ S, ν s - ∑ k ∈ Finset.range m, c k * (s : 𝓞 K) ^ k ∈ P ^ m) {M : ℝ}
    (hν : ∀ s ∈ S, house (algebraMap (𝓞 K) K (ν s)) ≤ M)
    (hlt : ((m + 1).factorial * ((L : ℝ) ^ m) ^ m * M) ^ Module.finrank ℚ K <
      (Ideal.absNorm P : ℝ) ^ m) {T : Finset ℕ} (hTS : T ⊆ S) (hT : T.card = m) {s' : ℕ}
    (hs' : s' ∈ S) (hs'T : s' ∉ T) :
    ∃ Q : K[X], Q.degree < m ∧ (∀ t ∈ T, Q.eval (t : K) = algebraMap (𝓞 K) K (ν t)) ∧
      Q.eval (s' : K) = algebraMap (𝓞 K) K (ν s') := by
  set x : Fin (m + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ)
    (fun j ↦ ((T.equivFin.symm (Fin.cast hT.symm j) : T) : ℕ)) s'
  have hxS : ∀ i, x i ∈ S := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [x] using hs'
    · simpa [x] using hTS (Subtype.mem _)
  have hxinj : Function.Injective x := by
    intro i j hij
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => rfl
      | cast b =>
        have : x (Fin.last m) ∈ T := by rw [hij]; simp [x]
        exact absurd (by simpa [x] using this) hs'T
    | cast a => induction j using Fin.lastCases with
      | last =>
        have : x (Fin.last m) ∈ T := by rw [← hij]; simp [x]
        exact absurd (by simpa [x] using this) hs'T
      | cast b =>
        simp only [x, Fin.snoc_castSucc] at hij
        have := T.equivFin.symm.injective (Subtype.val_injective hij)
        rw [Fin.cast_inj] at this
        rw [this]
  have hdet := det_eq_zero_of_sub_sum_mem_pow x (fun i ↦ hS _ (hxS i)) (fun i ↦ ν (x i))
    (fun j ↦ c j) (fun i ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ c k * (x i : 𝓞 K) ^ k)]
      exact hc _ (hxS i)) (fun i ↦ hν _ (hxS i)) hlt
  have hdetK : (Matrix.of fun i j ↦ (Fin.snoc (α := fun _ ↦ K)
      (fun j' : Fin m ↦ ((x i : ℕ) : K) ^ (j' : ℕ)) (algebraMap (𝓞 K) K (ν (x i))) j : K)).det
      = 0 := by
    have := congrArg (algebraMap (𝓞 K) K) hdet
    rw [RingHom.map_det, map_zero] at this
    convert this using 2
    ext i j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j <;> simp
  obtain ⟨Q, hQ, hQx⟩ := POLY.Polynomial.exists_degree_lt_eval_eq_of_det_eq_zero
    (x := fun i ↦ ((x i : ℕ) : K)) (Nat.cast_injective.comp hxinj) _ hdetK
  refine ⟨Q, hQ, fun t ht ↦ ?_, by simpa [x] using hQx (Fin.last m)⟩
  simpa [x] using hQx (Fin.castSucc (Fin.cast hT (T.equivFin ⟨t, ht⟩)))

/-- **One residue class lies on one polynomial.** Let `S` be a set of more than `m` natural
numbers below `L`, and `ν_s ∈ 𝓞 K` (`s ∈ S`) with `ν_s ≡ ∑_{k < m} c_k s^k (mod 𝔭^m)` and house
at most `M`. If `((m + 1)! L^(m²) M)^[K : ℚ] < N(𝔭)^m`, then there is a polynomial `Q ∈ K[X]` of
degree less than `m` with `Q(s) = ν_s` for all `s ∈ S`. -/
theorem exists_degree_lt_forall_eval_eq {P : Ideal (𝓞 K)} {m L : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s < L) (hmS : m < S.card) (ν : ℕ → 𝓞 K) (c : ℕ → 𝓞 K)
    (hc : ∀ s ∈ S, ν s - ∑ k ∈ Finset.range m, c k * (s : 𝓞 K) ^ k ∈ P ^ m) {M : ℝ}
    (hν : ∀ s ∈ S, house (algebraMap (𝓞 K) K (ν s)) ≤ M)
    (hlt : ((m + 1).factorial * ((L : ℝ) ^ m) ^ m * M) ^ Module.finrank ℚ K <
      (Ideal.absNorm P : ℝ) ^ m) :
    ∃ Q : K[X], Q.degree < m ∧ ∀ s ∈ S, Q.eval (s : K) = algebraMap (𝓞 K) K (ν s) := by
  classical
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hmS.le
  have hstep := fun s' hs' hs'T ↦
    exists_degree_lt_eval_eq_of_notMem hS ν c hc hν hlt hTS hT (s' := s') hs' hs'T
  obtain ⟨s₀, hs₀⟩ : (S \ T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hTS]
    omega
  obtain ⟨Q, hQ, hQT, -⟩ := hstep s₀ (Finset.mem_sdiff.1 hs₀).1 (Finset.mem_sdiff.1 hs₀).2
  refine ⟨Q, hQ, fun s hs ↦ ?_⟩
  by_cases hsT : s ∈ T
  · exact hQT s hsT
  · obtain ⟨Q', hQ', hQ'T, hQ's⟩ := hstep s hs hsT
    have : Q' = Q := by
      refine eq_of_degree_sub_lt_of_eval_finset_eq (T.image fun t : ℕ ↦ (t : K)) ?_ ?_
      · rw [Finset.card_image_of_injective _ Nat.cast_injective, hT]
        exact (degree_sub_le Q' Q).trans_lt (max_lt hQ' hQ)
      · intro z hz
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
        rw [hQ'T t ht, hQT t ht]
    rw [← this]
    exact hQ's

end NumberField


namespace Polynomial

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The coefficients of a polynomial over `R[X]` have bounded degree. -/
private theorem exists_forall_natDegree_coeff_le {R : Type*} [Semiring R] (G : R[X][X]) :
    ∃ D, ∀ i, (G.coeff i).natDegree ≤ D := by
  refine ⟨(Finset.range (G.natDegree + 1)).sup fun i ↦ (G.coeff i).natDegree, fun i ↦ ?_⟩
  by_cases hi : i ≤ G.natDegree
  · exact Finset.le_sup (f := fun i ↦ (G.coeff i).natDegree)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · simp [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]

/-- The sum of the houses of the coefficients `g_{ij}`, `i < deg_y G`, `j ≤ D`, of
`G = ∑ g_{ij} t^j y^i`. -/
private noncomputable def coeffHouseSum (G : (𝓞 K)[X][X]) (D : ℕ) : ℝ :=
  ∑ i ∈ Finset.range G.natDegree, ∑ j ∈ Finset.range (D + 1),
    house (algebraMap (𝓞 K) K ((G.coeff i).coeff j))

private theorem coeffHouseSum_nonneg (G : (𝓞 K)[X][X]) (D : ℕ) : 0 ≤ coeffHouseSum G D :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ house_nonneg _

/-- The choice of the base point `t₁` and the prime `𝔭`: every root of `G(t₁, y)` modulo `𝔭` is
simple, and the norm of `𝔭` exceeds a prescribed bound depending on `t₁`. -/
private theorem exists_int_isMaximal {G : (𝓞 K)[X][X]} (hm : G.Monic) (hd : G.natDegree ≠ 0)
    (hsep : ((G.map (mapRingHom (algebraMap (𝓞 K) K))).map
      (algebraMap K[X] (FractionRing K[X]))).Separable) (C : ℤ → ℝ) :
    ∃ t₁ : ℤ, ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ C t₁ < Ideal.absNorm P ∧
      ∀ r : 𝓞 K, (G.map (evalRingHom (t₁ : 𝓞 K))).eval r ∈ P →
        (G.derivative.map (evalRingHom (t₁ : 𝓞 K))).eval r ∉ P := by
  obtain ⟨ρ, hρ, U, V, hUV⟩ := exists_mul_add_mul_eq_C
    ((algebraMap K[X] (FractionRing K[X])).comp (mapRingHom (algebraMap (𝓞 K) K))) hm hd
    (by rwa [← map_map])
  obtain ⟨t₁, ht₁⟩ : ∃ t : ℤ, ρ.eval (t : 𝓞 K) ≠ 0 := by
    by_contra! h
    exact hρ (eq_zero_of_infinite_isRoot ρ
      (Set.infinite_of_injective_forall_mem Int.cast_injective h))
  obtain ⟨P, hP, hρP, hq⟩ := POLY.exists_isMaximal_notMem_lt_absNorm ht₁ (C t₁)
  refine ⟨t₁, P, hP, hq, fun r hr h ↦ hρP ?_⟩
  have := congrArg (fun F ↦ (F.map (evalRingHom (t₁ : 𝓞 K))).eval r) hUV
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, map_C, eval_C,
    coe_evalRingHom] at this
  rw [← this]
  exact P.add_mem (P.mul_mem_right _ hr) (P.mul_mem_right _ h)

omit [NumberField K] in
open scoped Classical in
/-- **The pigeonhole step.** If `μ_s` is a root of `G(t₁ + q s, y)` for every `s` and `q ∈ 𝔭`,
then some root `r` of `G(t₁, y)` modulo `𝔭` is congruent to `μ_s` for more than `B` values
`s < d B + 1`, `d = deg_y G`. -/
private theorem exists_lt_card_filter {G : (𝓞 K)[X][X]} (hm : G.Monic) {P : Ideal (𝓞 K)}
    [P.IsMaximal] {t₁ q : 𝓞 K} (hq : q ∈ P) (μ : ℕ → 𝓞 K)
    (hμ : ∀ s : ℕ, (G.map (evalRingHom (t₁ + q * s))).eval (μ s) = 0) (B : ℕ) :
    ∃ r : 𝓞 K, (G.map (evalRingHom t₁)).eval r ∈ P ∧
      B < ((Finset.range (G.natDegree * B + 1)).filter fun s ↦ μ s - r ∈ P).card := by
  set π := Ideal.Quotient.mk P
  set G₁ := G.map (evalRingHom t₁)
  have hG₁ : G₁.map π ≠ 0 := ((hm.map _).map _).ne_zero
  have hf : ∀ s ∈ Finset.range (G.natDegree * B + 1), π (μ s) ∈ (G₁.map π).roots.toFinset :=
    fun s _ ↦ by
      rw [Multiset.mem_toFinset, mem_roots hG₁, IsRoot,
        ← POLY.Polynomial.map_map_evalRingHom_add_mul hq G _ s, eval_map, eval₂_hom, hμ, map_zero]
  have hcard : (G₁.map π).roots.toFinset.card * B < (Finset.range (G.natDegree * B + 1)).card := by
    have h1 : (G₁.map π).roots.toFinset.card ≤ G.natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        (natDegree_map_le.trans (hm.natDegree_map _).le))
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ h1)
  obtain ⟨y, hy, hS⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hcard
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨r, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots hG₁, IsRoot, eval_map, eval₂_hom] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.1 hy
  · convert hS using 3
    exact Ideal.Quotient.eq.symm

/-- **The archimedean bound.** A root `μ` of `G(t₁ + q s, y)` with `s < L` and `q ≥ 1` has house
at most `(A + 1) (|t₁| + L + 1)^D q^D`. -/
private theorem house_le_of_lt {G : (𝓞 K)[X][X]} (hm : G.Monic) {D : ℕ}
    (hD : ∀ i, (G.coeff i).natDegree ≤ D) (t₁ : ℤ) {q L s : ℕ} (hq : 1 ≤ q) (hs : s < L)
    {μ : 𝓞 K} (hμ : (G.map (evalRingHom ((t₁ + q * s : ℤ) : 𝓞 K))).eval μ = 0) :
    house (algebraMap (𝓞 K) K μ) ≤
      (coeffHouseSum G D + 1) * (|(t₁ : ℝ)| + L + 1) ^ D * (q : ℝ) ^ D := by
  have h1 := POLY.house_le_of_eval_map_evalRingHom_eq_zero hm hD _ hμ
  have hA := coeffHouseSum_nonneg G D
  have hs : (s : ℝ) < L := by exact_mod_cast hs
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : |((t₁ + q * s : ℤ) : ℝ)| + 1 ≤ (|(t₁ : ℝ)| + L + 1) * q := by
    push_cast
    have := abs_add_le (t₁ : ℝ) ((q : ℝ) * s)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ q * s)] at this
    nlinarith [abs_nonneg (t₁ : ℝ)]
  have hn1 : (1 : ℝ) ≤ (|((t₁ + q * s : ℤ) : ℝ)| + 1) ^ D :=
    one_le_pow₀ (le_add_of_nonneg_left (abs_nonneg _))
  calc _ ≤ coeffHouseSum G D * (|((t₁ + q * s : ℤ) : ℝ)| + 1) ^ D + 1 := h1
    _ ≤ (coeffHouseSum G D + 1) * (|((t₁ + q * s : ℤ) : ℝ)| + 1) ^ D := by nlinarith
    _ ≤ (coeffHouseSum G D + 1) * ((|(t₁ : ℝ)| + L + 1) * q) ^ D := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc]

/-- The final inequality: if `C^e < q`, then `(C q^D)^e < q^(e D + 1)`. -/
private theorem mul_pow_pow_lt {C q : ℝ} {D e : ℕ} (hq : C ^ e < q) (hq0 : 0 < q) :
    (C * q ^ D) ^ e < q ^ (e * D + 1) := by
  rw [mul_pow, ← pow_mul, pow_succ, mul_comm D e, mul_comm (C ^ e)]
  exact mul_lt_mul_of_pos_left hq (pow_pos hq0 _)

/-- **The conclusion.** If a polynomial `Q` of degree less than `m` takes the values `μ_s` at
more than `D + d m` natural numbers `s`, where `μ_s` is a root of `G(t₁ + q s, y)`, then
`Q((t - t₁)/q)` is a root of `G` in `K[t]`. -/
private theorem eval_comp_eq_zero {G : (𝓞 K)[X][X]} (hm : G.Monic) {D : ℕ}
    (hD : ∀ i, (G.coeff i).natDegree ≤ D) (t₁ : ℤ) {q m : ℕ} (hq : q ≠ 0) {S : Finset ℕ}
    (hS : D + G.natDegree * m < S.card) {Q : K[X]} (hQ : Q.degree < m) (μ : ℕ → 𝓞 K)
    (hμ : ∀ s ∈ S, (G.map (evalRingHom ((t₁ + q * s : ℤ) : 𝓞 K))).eval (μ s) = 0)
    (hQS : ∀ s ∈ S, Q.eval (s : K) = algebraMap (𝓞 K) K (μ s)) :
    (G.map (mapRingHom (algebraMap (𝓞 K) K))).eval
      (Q.comp (C (q : K)⁻¹ * (X - C (t₁ : K)))) = 0 := by
  classical
  set GK := G.map (mapRingHom (algebraMap (𝓞 K) K))
  set Q' := Q.comp (C (q : K)⁻¹ * (X - C (t₁ : K)))
  have hq' : (q : K) ≠ 0 := by exact_mod_cast hq
  have hinj : Function.Injective fun s : ℕ ↦ ((t₁ + q * s : ℤ) : K) := fun a b hab ↦ by
    simpa [hq'] using hab
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    (S.image fun s : ℕ ↦ ((t₁ + q * s : ℤ) : K)) (fun z hz ↦ ?_) ?_
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    have hmap : GK.map (evalRingHom ((t₁ + q * s : ℤ) : K)) =
        (G.map (evalRingHom ((t₁ + q * s : ℤ) : 𝓞 K))).map (algebraMap (𝓞 K) K) := by
      simp only [GK, map_map]
      congr 1
      refine _root_.Polynomial.ringHom_ext (fun a ↦ by simp) ?_
      simp
    have hQ' : Q'.eval ((t₁ + q * s : ℤ) : K) = algebraMap (𝓞 K) K (μ s) := by
      rw [← hQS s hs]
      simp [Q', eval_comp, hq']
    rw [← coe_evalRingHom, ← eval₂_hom, ← eval_map, hmap, coe_evalRingHom, hQ', eval_map,
      eval₂_hom, hμ s hs, map_zero]
  · rw [Finset.card_image_of_injective _ hinj]
    have hQd : Q'.natDegree ≤ m := by
      refine (natDegree_comp_le).trans ?_
      have h1 : Q.natDegree ≤ m := natDegree_le_of_degree_le hQ.le
      have h2 : (C (q : K)⁻¹ * (X - C (t₁ : K))).natDegree ≤ 1 :=
        natDegree_C_mul_le _ _ |>.trans (natDegree_X_sub_C_le _)
      nlinarith
    have hGK : ∀ i, (GK.coeff i).natDegree ≤ D := fun i ↦ by
      rw [coeff_map]
      exact natDegree_map_le.trans (hD i)
    have := natDegree_eval_le GK Q' hGK hQd
    rw [hm.natDegree_map] at this
    exact this.trans_lt hS

/-- **Hilbert's irreducibility theorem, integral root version.** Let `K` be a number field and
`G ∈ 𝓞 K[t][y]` monic in `y`, separable over `K(t)` and without a root in `K[t]`. Then there is
an integer `n` such that `G(n, y)` has no root in `𝓞 K`. The proof is the `𝔭`-adic form of
Dörge's argument described in the module docstring. -/
theorem exists_forall_eval_ne_zero {G : (𝓞 K)[X][X]} (hm : G.Monic)
    (hsep : ((G.map (mapRingHom (algebraMap (𝓞 K) K))).map
      (algebraMap K[X] (FractionRing K[X]))).Separable)
    (hroot : ∀ Q : K[X], (G.map (mapRingHom (algebraMap (𝓞 K) K))).eval Q ≠ 0) :
    ∃ n : ℤ, ∀ μ : 𝓞 K, (G.map (evalRingHom (n : 𝓞 K))).eval μ ≠ 0 := by
  classical
  by_cases hd : G.natDegree = 0
  · exact ⟨0, fun μ ↦ by simp [eq_one_of_monic_natDegree_zero hm hd]⟩
  obtain ⟨D, hD⟩ := exists_forall_natDegree_coeff_le G
  set e := Module.finrank ℚ K
  set m := e * D + 1
  set L := G.natDegree * (D + G.natDegree * m) + 1
  set C₃ : ℤ → ℝ := fun t ↦ (m + 1).factorial * ((L : ℝ) ^ m) ^ m *
    ((coeffHouseSum G D + 1) * (|(t : ℝ)| + L + 1) ^ D)
  obtain ⟨t₁, P, hP, hq, hP'⟩ := exists_int_isMaximal hm hd hsep fun t ↦ C₃ t ^ e
  have hC₃ : 0 ≤ C₃ t₁ := by have := coeffHouseSum_nonneg G D; positivity
  set q := Ideal.absNorm P
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (pow_nonneg hC₃ e) hq
  have hq1 : 1 ≤ q := by exact_mod_cast hq0
  by_contra! hcon
  choose μ hμ using hcon
  have hμ' : ∀ s : ℕ, (G.map (evalRingHom ((t₁ : 𝓞 K) + (q : 𝓞 K) * (s : 𝓞 K)))).eval
      (μ (t₁ + q * s)) = 0 := fun s ↦ by
    have := hμ (t₁ + q * s)
    push_cast at this
    exact this
  obtain ⟨r, hr, hS⟩ := exists_lt_card_filter hm (Ideal.absNorm_mem P)
    (fun s ↦ μ (t₁ + q * s)) hμ' (D + G.natDegree * m)
  obtain ⟨c, hc⟩ := POLY.Polynomial.exists_forall_sub_sum_mem_pow G (Ideal.absNorm_mem P) hr
    (hP' r hr) m
  set S := (Finset.range L).filter fun s : ℕ ↦ μ (t₁ + q * s) - r ∈ P
  have hSL : ∀ s ∈ S, s < L := fun s hs ↦ Finset.mem_range.1 (Finset.mem_filter.1 hs).1
  have hmS : m < S.card := by
    have : m ≤ D + G.natDegree * m := le_add_left (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hd))
    omega
  have hlt : ((m + 1).factorial * ((L : ℝ) ^ m) ^ m *
      ((coeffHouseSum G D + 1) * (|(t₁ : ℝ)| + L + 1) ^ D * (q : ℝ) ^ D)) ^ e <
      (q : ℝ) ^ m := by
    simpa only [C₃, mul_assoc] using mul_pow_pow_lt hq hq0 (D := D)
  obtain ⟨Q, hQ, hQS⟩ := POLY.exists_degree_lt_forall_eval_eq hSL hmS
    (fun s ↦ μ (t₁ + q * s)) c (fun s hs ↦ hc s _ (Finset.mem_filter.1 hs).2 (hμ' s))
    (fun s hs ↦ house_le_of_lt hm hD t₁ hq1 (hSL s hs) (hμ _)) hlt
  exact hroot _ (eval_comp_eq_zero hm hD t₁ (by omega) hS hQ _ (fun s _ ↦ hμ _) hQS)

/-- In characteristic zero, the derivative commutes with `scaleRoots`. -/
private theorem derivative_scaleRoots {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (p : R[X])
    (r : R) : derivative (p.scaleRoots r) = (derivative p).scaleRoots r := by
  ext n
  rw [coeff_derivative, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative,
    natDegree_derivative, Nat.sub_sub, add_comm 1 n]
  ring

/-- Over a domain of characteristic zero, `scaleRoots` by a unit preserves separability. -/
private theorem separable_scaleRoots {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : R[X]}
    (hp : p.Separable) {r : R} (hr : IsUnit r) : (p.scaleRoots r).Separable := by
  rw [Separable, derivative_scaleRoots]
  exact isCoprime_scaleRoots _ _ r hr hp

/-- A monic polynomial over `K[t]`, `K` a number field, becomes a monic polynomial with
coefficients in `𝓞 K[t]` after scaling its roots by a nonzero element of `𝓞 K`. -/
theorem exists_map_eq_scaleRoots {R : K[X][X]} (hR : R.Monic) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∃ G : (𝓞 K)[X][X], G.Monic ∧
      G.map (mapRingHom (algebraMap (𝓞 K) K)) = R.scaleRoots (C (algebraMap (𝓞 K) K a)) := by
  obtain ⟨N, hN⟩ := exists_forall_natDegree_coeff_le R
  obtain ⟨⟨b, hb⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
    (Finset.range (R.natDegree + 1) ×ˢ Finset.range (N + 1))
    (fun ij : ℕ × ℕ ↦ (R.coeff ij.1).coeff ij.2) (S := K)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hint' : ∀ i j, (algebraMap (𝓞 K) K b * (R.coeff i).coeff j) ∈
      Set.range (algebraMap (𝓞 K) K) := fun i j ↦ by
    by_cases hi : i ≤ R.natDegree
    · by_cases hj : j ≤ N
      · obtain ⟨y, hy⟩ := hint (i, j) (Finset.mem_product.2
          ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi), Finset.mem_range.2 (Nat.lt_succ_of_le hj)⟩)
        exact ⟨y, by rw [hy, Algebra.smul_def]⟩
      · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt ((hN i).trans_lt (not_le.1 hj))]; simp⟩
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; simp⟩
  refine ⟨b, hb0, ?_⟩
  have hlifts : R.scaleRoots (C (algebraMap (𝓞 K) K b)) ∈
      lifts (mapRingHom (algebraMap (𝓞 K) K)) := by
    refine (lifts_iff_coeff_lifts _).2 fun i ↦ ?_
    rw [coeff_scaleRoots, ← C_pow]
    refine (lifts_iff_coeff_lifts _).2 fun j ↦ ?_
    rw [coeff_mul_C]
    rcases Nat.lt_or_ge i R.natDegree with hi | hi
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
      obtain ⟨y, hy⟩ := hint' i j
      exact ⟨y * b ^ k, by rw [show R.natDegree - i = k + 1 by omega, map_mul, hy, map_pow]; ring⟩
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases hi.eq_or_lt with h | h
      · rw [← h, hR.coeff_natDegree, coeff_one]
        exact ⟨if j = 0 then 1 else 0, by split_ifs <;> simp⟩
      · rw [coeff_eq_zero_of_natDegree_lt h]
        exact ⟨0, by simp⟩
  obtain ⟨G, hG, -, hGm⟩ := lifts_and_natDegree_eq_and_monic hlifts
    ((monic_scaleRoots_iff _).2 hR)
  exact ⟨G, hGm, hG⟩

/-- **Hilbert's irreducibility theorem, one specialization**: over a number field `K`, a monic
irreducible `F ∈ K[t][x]` has an irreducible specialization `F(t₀, x) ∈ K[x]` at some integer
`t₀`. Hilbert (1892); Prasolov, Theorem 2.4.1, p. 65 (over `ℚ`), with Dörge's proof on
pp. 65–68. The proof combines the resolvent reduction
(`POLY.Polynomial.exists_monic_separable_resolvent`) with the `𝔭`-adic form of Dörge's argument
(`POLY.Polynomial.exists_forall_eval_ne_zero`). -/
theorem exists_irreducible_map_evalRingHom {F : K[X][X]} (hm : F.Monic) (hF : Irreducible F) :
    ∃ t₀ : ℤ, Irreducible (F.map (evalRingHom (t₀ : K))) := by
  have hirr : Irreducible (F.map (algebraMap K[X] (FractionRing K[X]))) :=
    hm.irreducible_iff_irreducible_map_fraction_map.1 hF
  obtain ⟨R, hRm, hRsep, hRroot, hRirr⟩ :=
    POLY.Polynomial.exists_monic_separable_resolvent hm hirr
  obtain ⟨a, ha0, G, hGm, hG⟩ := exists_map_eq_scaleRoots hRm
  set a' := algebraMap (𝓞 K) K a
  have ha' : a' ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 ha0
  have hsep : ((G.map (mapRingHom (algebraMap (𝓞 K) K))).map
      (algebraMap K[X] (FractionRing K[X]))).Separable := by
    rw [hG, map_scaleRoots _ _ _ (by rw [hRm.leadingCoeff, map_one]; exact one_ne_zero)]
    refine separable_scaleRoots hRsep (IsUnit.mk0 _ ?_)
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), C_eq_zero]
    exact ha'
  have hroot : ∀ Q : K[X], (G.map (mapRingHom (algebraMap (𝓞 K) K))).eval Q ≠ 0 := by
    intro Q hQ
    have h1 : R.eval (C a'⁻¹ * Q) = 0 := by
      have := scaleRoots_eval_mul R (C a'⁻¹ * Q) (C a')
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha', C_1, one_mul, ← hG, hQ] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (C_ne_zero.2 ha'))
    exact hRroot (algebraMap _ _ (C a'⁻¹ * Q)) (by rw [IsRoot, eval_map, eval₂_hom, h1, map_zero])
  obtain ⟨n, hn⟩ := exists_forall_eval_ne_zero hGm hsep hroot
  refine ⟨n, hRirr K (evalRingHom (n : K)) fun z hz ↦ ?_⟩
  have hmap : (G.map (evalRingHom (n : 𝓞 K))).map (algebraMap (𝓞 K) K) =
      (R.map (evalRingHom (n : K))).scaleRoots a' := by
    have ha'' : a' = evalRingHom (n : K) (C a') := by simp
    rw [ha'', ← map_scaleRoots _ _ _ (by rw [hRm.leadingCoeff, map_one]; exact one_ne_zero), ← hG,
      map_map, map_map]
    congr 1
    refine _root_.Polynomial.ringHom_ext (fun x ↦ by simp) ?_
    simp
  have hw : ((G.map (evalRingHom (n : 𝓞 K))).map (algebraMap (𝓞 K) K)).eval (a' * z) = 0 := by
    rw [hmap, scaleRoots_eval_mul, hz.eq_zero, mul_zero]
  have hint : IsIntegral (𝓞 K) (a' * z) :=
    ⟨G.map (evalRingHom (n : 𝓞 K)), hGm.map _, by rwa [eval_map] at hw⟩
  obtain ⟨w, hw'⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine hn w ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).1 ?_)
  rw [← eval₂_hom, ← eval_map, hw', hw]

end Polynomial

end POLY

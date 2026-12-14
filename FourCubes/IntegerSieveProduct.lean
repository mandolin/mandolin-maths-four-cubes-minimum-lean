module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace IntegerBoxSieve

/-- The tail of a finite sum of reciprocal squares is bounded by the
telescoping majorant `1 / ((n-1) * n)`. -/
theorem sum_inv_sq_le_of_lt (B : ℕ) (hB : 0 < B) (S : Finset ℕ)
    (hS : ∀ p ∈ S, B < p) :
    ∑ p ∈ S, (1 : ℚ)/(p : ℚ)^2 ≤ 1/(B : ℚ) := by
  let F (i : ℕ) : ℚ := 1/((B+i : ℕ) : ℚ) - 1/((B+i+1 : ℕ) : ℚ)
  let ix (p : ℕ) := p-(B+1)
  have hF (i : ℕ) : 0 ≤ F i := by
    apply sub_nonneg.mpr
    push_cast
    apply one_div_le_one_div_of_le
    · have : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
      positivity
    · linarith
  have hterm (p : ℕ) (hp : p ∈ S) : (1 : ℚ)/(p : ℚ)^2 ≤ F (ix p) := by
    have hBp := hS p hp
    have h₁ : B+ix p = p-1 := by dsimp [ix]; omega
    have h₂ : B+ix p+1 = p := by dsimp [ix]; omega
    have hp' : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
    unfold F
    rw [h₂,h₁,Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one]
    have hp0 : 0 < (p : ℚ) := by linarith
    have hm0 : 0 < (p : ℚ)-1 := by linarith
    have he : 1/((p : ℚ)-1) - 1/(p : ℚ) = 1/((p : ℚ)*((p : ℚ)-1)) := by
      field_simp [hp0.ne',hm0.ne']
      ring
    rw [he,pow_two]
    exact one_div_le_one_div_of_le (mul_pos hp0 hm0)
      (mul_le_mul_of_nonneg_left (by linarith) hp0.le)
  have hinj : Set.InjOn ix (↑S : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hS a ha
    have hb' := hS b hb
    dsimp [ix] at hab
    omega
  let n := S.sup id + 1
  have hsub : S.image ix ⊆ Finset.range n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_range.mpr
    exact (Nat.sub_le _ _).trans_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hp))
  have htele (k : ℕ) : ∑ i ∈ Finset.range k, F i =
      (1 : ℚ)/(B : ℚ) - 1/((B+k : ℕ) : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ,ih]
        unfold F
        rw [← Nat.add_assoc]
        ring
  calc
    _ ≤ ∑ p ∈ S, F (ix p) := Finset.sum_le_sum hterm
    _ = ∑ i ∈ S.image ix, F i := (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.range n, F i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hF i)
    _ ≤ _ := by rw [htele]; exact sub_le_self _ (by positivity)

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (S : Finset ι)
    (x : ι → ℚ) (h₀ : ∀ p ∈ S, 0 ≤ x p) (h₁ : ∀ p ∈ S, x p ≤ 1) :
    1 - (∑ p ∈ S, x p) ≤ ∏ p ∈ S, (1-x p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      rw [Finset.sum_insert hp,Finset.prod_insert hp]
      have hs : 0 ≤ ∑ j ∈ S, x j :=
        Finset.sum_nonneg (fun j hj => h₀ j (Finset.mem_insert_of_mem hj))
      have he := ih (fun j hj => h₀ j (Finset.mem_insert_of_mem hj))
        (fun j hj => h₁ j (Finset.mem_insert_of_mem hj))
      calc
        _ ≤ (1-x p)*(1-(∑ j ∈ S, x j)) := by
          nlinarith [mul_nonneg (h₀ p (Finset.mem_insert_self _ _)) hs]
        _ ≤ _ := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (h₁ p (Finset.mem_insert_self _ _)))

/-- Positive local proportions with losses bounded by a reciprocal square
have a uniform positive lower bound for every finite product. -/
theorem uniform_product_lower_bound (w : ℕ → ℚ) (hw : ∀ p, 0 < w p ∧ w p ≤ 1)
    (C : ℚ) (hC : 0 ≤ C) (hloss : ∀ p > 0, 1-w p ≤ C/(p : ℚ)^2) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ S : Finset ℕ, δ ≤ ∏ p ∈ S, w p := by
  classical
  obtain ⟨B,hB⟩ := exists_nat_gt (2*C + 1)
  have hB' : (0 : ℚ) < (B : ℚ) := by linarith
  have hB0 : 0 < B := by exact_mod_cast hB'
  let head := Finset.range (B+1)
  let δ := (∏ p ∈ head, w p)/2
  have hhead : 0 < ∏ p ∈ head, w p := Finset.prod_pos (fun p _ => (hw p).1)
  refine ⟨δ,div_pos hhead (by positivity),fun S => ?_⟩
  let A := S.filter (fun p => p ≤ B)
  let T := S.filter (fun p => ¬p ≤ B)
  have hA : A ⊆ head := fun _ hp => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
  have hT (p : ℕ) (hp : p ∈ T) : B < p := lt_of_not_ge (Finset.mem_filter.mp hp).2
  have hheadle : (∏ p ∈ head, w p) ≤ ∏ p ∈ A, w p :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hA (fun p _ => (hw p).1.le) (fun p _ _ => (hw p).2)
  have hs : ∑ p ∈ T, (1-w p) ≤ 1/2 := by
    calc
      _ ≤ ∑ p ∈ T, C*((1 : ℚ)/(p : ℚ)^2) := Finset.sum_le_sum (fun p hp => by
        rw [mul_one_div]; exact hloss p (lt_trans hB0 (hT p hp)))
      _ ≤ C*(1/(B : ℚ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_of_lt B hB0 T hT) hC
      _ ≤ _ := by rw [mul_one_div,div_le_iff₀ hB']; linarith
  have hTle : (1/2 : ℚ) ≤ ∏ p ∈ T, w p := by
    have ht := one_sub_sum_le_prod_one_sub T (fun p => 1-w p)
      (fun p _ => sub_nonneg.mpr (hw p).2) (fun p _ => by linarith [(hw p).1])
    simp only [sub_sub_cancel] at ht
    exact (by linarith : (1/2 : ℚ) ≤ 1 - ∑ p ∈ T, (1-w p)).trans ht
  calc
    δ = (∏ p ∈ head, w p)*(1/2) := by dsimp [δ]; ring
    _ ≤ (∏ p ∈ A, w p)*(∏ p ∈ T, w p) :=
      mul_le_mul hheadle hTle (by positivity) (hhead.le.trans hheadle)
    _ = _ := Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ B) w

end IntegerBoxSieve

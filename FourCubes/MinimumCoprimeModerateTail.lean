module

public import FourCubes.MinimumCoprimeSieve

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial IntegerBoxSieve

set_option maxHeartbeats 900000 in
private theorem count_divisible_at_medium_prime
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (N p : ℕ) (hp : p.Prime) (hN : p ≤ 2*N+1) :
    (minimumBoxCount (fun s => ∀ j, (p : ℤ) ∣ (H j).eval s) N : ℚ) ≤
      (2^15 * (1 - coprimeLocalProportion H p)) * (minimumIntegerBox N).card := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let A := coprimeBadResidues H p
  have hpred : (fun s => IntegerBoxSieve.reduce p s ∈ A) =
      (fun s => ∀ j, (p : ℤ) ∣ (H j).eval s) := by
    funext s
    apply propext
    have he (j : Fin 4) : (map (Int.castRingHom (ZMod p)) (H j)).eval (IntegerBoxSieve.reduce p s) =
        ((H j).eval s : ZMod p) :=
      (eval_map _ _ _).trans (eval₂_comp (Int.castRingHom (ZMod p)) s (H j)).symm
    simp only [A,coprimeBadResidues,Finset.mem_filter,Finset.mem_univ,true_and,he,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hboxes : IntegerBoxSieve.box TestVariable N = minimumIntegerBox N := by
    ext s
    rw [IntegerBoxSieve.mem_box]
    simp only [minimumIntegerBox,Fintype.mem_piFinset,Finset.mem_Icc]
  have hc := IntegerBoxSieve.boxCount_le_card_mul_div_add_one_pow p A N
  rw [hpred,show Fintype.card TestVariable = 15 by decide] at hc
  simp only [IntegerBoxSieve.boxCount, hboxes] at hc
  let L := 2*N+1
  let q := (2*N)/p+1
  have hq : q*p ≤ 2*L := by
    have hd := Nat.div_mul_le_self (2*N) p
    calc
      q*p = (2*N/p)*p+p := by simp [q,Nat.add_mul]
      _ ≤ 2*N+(2*N+1) := Nat.add_le_add hd hN
      _ ≤ 2*L := by dsimp only [L]; omega
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hqQ : (q : ℚ) ≤ 2*(L : ℚ)/(p : ℚ) := (le_div_iff₀ hpQ).mpr (by exact_mod_cast hq)
  rw [coprime_local_loss_eq_bad_proportion H p, minimum_integer_box_card]
  calc
    _ ≤ (A.card : ℚ)*(q : ℚ)^15 := by
      unfold minimumBoxCount
      exact_mod_cast (show _ ≤ A.card*q^15 from hc)
    _ ≤ (A.card : ℚ)*(2*(L : ℚ)/(p : ℚ))^15 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqQ _) (by positivity)
    _ = _ := by simp only [A,L,Nat.cast_pow]; field_simp

/-- The primes above the fixed threshold and at most the side length of
the box contribute a proportion at most a constant times `1/M`. -/
theorem count_moderate_primes_le
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (C : ℚ) (hC : 0 ≤ C)
    (hloc : ∀ p : ℕ, p.Prime → 1 - coprimeLocalProportion H p ≤ C/(p : ℚ)^2)
    (M N : ℕ) (hM : 0 < M) :
    (minimumBoxCount (fun s => ∃ p : ℕ, M < p ∧ p ≤ 2*N+1 ∧ p.Prime ∧
      ∀ j, (p : ℤ) ∣ (H j).eval s) N : ℚ) ≤
      (2^15*C/M) * (minimumIntegerBox N).card := by
  classical
  let P := (Finset.range (2*N+2)).filter fun p => M < p ∧ p.Prime
  let Bad (p : ℕ) (s : TestVariable → ℤ) := ∀ j, (p : ℤ) ∣ (H j).eval s
  let S (p : ℕ) := @Finset.filter _ (Bad p) (Classical.decPred _) (minimumIntegerBox N)
  have hc : minimumBoxCount (fun s => ∃ p : ℕ, M < p ∧ p ≤ 2*N+1 ∧ p.Prime ∧ Bad p s) N ≤
      ∑ p ∈ P, minimumBoxCount (Bad p) N := by
    unfold minimumBoxCount
    refine (Finset.card_le_card (t := P.biUnion S) ?_).trans (Finset.card_biUnion_le)
    intro s hs
    simp only [Finset.mem_filter] at hs
    obtain ⟨hs,p,hmp,hpn,hp,hd⟩ := hs
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),hmp,hp⟩,by simp only [S,Finset.mem_filter]; exact ⟨hs,hd⟩⟩
  have hsum := IntegerBoxSieve.sum_inv_sq_le_of_lt M hM P
    (fun p hp => (Finset.mem_filter.mp hp).2.1)
  change (minimumBoxCount (fun s => ∃ p : ℕ, M < p ∧ p ≤ 2*N+1 ∧ p.Prime ∧ Bad p s) N : ℚ) ≤ _
  calc
    _ ≤ ∑ p ∈ P, (minimumBoxCount (Bad p) N : ℚ) := by exact_mod_cast hc
    _ ≤ ∑ p ∈ P, (2^15*C/(p : ℚ)^2) * (minimumIntegerBox N).card := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hr,_,hprime⟩ := Finset.mem_filter.mp hp
      have hpn : p ≤ 2*N+1 := by have := Finset.mem_range.mp hr; omega
      refine (count_divisible_at_medium_prime H N p hprime hpn).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hloc p hprime) (by positivity)) (by positivity)
    _ = (2^15*C) * (∑ p ∈ P, 1/(p : ℚ)^2) * (minimumIntegerBox N).card := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [div_eq_mul_inv,one_mul,mul_assoc]
    _ ≤ _ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ 2^15*C by positivity))
        (show (0 : ℚ) ≤ (minimumIntegerBox N).card by positivity)

end FourCubes.Minimum

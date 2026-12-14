module

public import FourCubes.FiniteFieldElimination
public import FourCubes.IntegerBoxSieve
public import FourCubes.IntegerSieveProduct
public import FourCubes.MinimumDensity
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

noncomputable def MinimumCoprimeSieveAux_goodResidues
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (p : ℕ) [NeZero p] :
    Finset (TestVariable → ZMod p) := by
  classical
  exact Finset.univ.filter fun a =>
    ∃ j, (map (Int.castRingHom (ZMod p)) (H j)).eval a ≠ 0

/-- The good residue proportion at a prime. At other integers the factor
is one, so that products can be taken over arbitrary finite index sets. -/
noncomputable def coprimeLocalProportion (H : Fin 4 → MvPolynomial TestVariable ℤ) (p : ℕ) : ℚ :=
  if hp : p.Prime then
    letI : NeZero p := ⟨hp.ne_zero⟩
    (MinimumCoprimeSieveAux_goodResidues H p).card / (p : ℚ)^15
  else 1

private theorem mem_goodResidues_reduce
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (p : ℕ) [NeZero p] (s : TestVariable → ℤ) :
    IntegerBoxSieve.reduce p s ∈ MinimumCoprimeSieveAux_goodResidues H p ↔ ∃ j, ¬ (p : ℤ) ∣ (H j).eval s := by
  classical
  have he (j : Fin 4) : (map (Int.castRingHom (ZMod p)) (H j)).eval (IntegerBoxSieve.reduce p s) =
      ((H j).eval s : ZMod p) :=
    (eval_map _ _ _).trans (eval₂_comp (Int.castRingHom (ZMod p)) s (H j)).symm
  simp only [MinimumCoprimeSieveAux_goodResidues,Finset.mem_filter,Finset.mem_univ,true_and,he]
  exact exists_congr (fun j => not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd ((H j).eval s) p))

private theorem coprimeLocalProportion_pos_le_one (H : Fin 4 → MvPolynomial TestVariable ℤ)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ s : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s)
    (p : ℕ) : 0 < coprimeLocalProportion H p ∧ coprimeLocalProportion H p ≤ 1 := by
  classical
  by_cases hp : p.Prime
  · letI : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨s,hs⟩ := hlocal p hp
    have hcard : (MinimumCoprimeSieveAux_goodResidues H p).card ≤ p^15 := by
      have h := Finset.card_le_univ (MinimumCoprimeSieveAux_goodResidues H p)
      rwa [Fintype.card_fun,ZMod.card,show Fintype.card TestVariable = 15 by decide] at h
    have hpos : 0 < (MinimumCoprimeSieveAux_goodResidues H p).card :=
      Finset.card_pos.mpr ⟨_,(mem_goodResidues_reduce H p s).mpr hs⟩
    rw [coprimeLocalProportion,dif_pos hp]
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
    exact ⟨by positivity,(div_le_one₀ (by positivity)).mpr (by exact_mod_cast hcard)⟩
  · simp [coprimeLocalProportion,hp]

set_option maxHeartbeats 900000 in
/-- A finite prime sieve gives a box count bounded below by the product of
the local proportions, times the fixed factor `2⁻¹⁵`. -/
theorem minimum_finite_prime_sieve_bound
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (N : ℕ) (hN : ∏ p ∈ P, p ≤ N) :
    ((∏ p ∈ P, coprimeLocalProportion H p) / 2^15) * (minimumIntegerBox N).card ≤
      (minimumBoxCount (fun s => ∀ p ∈ P, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s) N : ℚ) := by
  classical
  let M := ∏ p ∈ P, p
  letI : NeZero M := ⟨Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero⟩
  letI (p : P) : NeZero p.val := ⟨(hp p p.property).ne_zero⟩
  let A (p : P) := MinimumCoprimeSieveAux_goodResidues H p
  letI : NeZero (∏ p ∈ P, id p) := ⟨Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero⟩
  let J : Finset (TestVariable → ZMod M) := IntegerBoxSieve.jointResidues P id A
  have hP : Set.Pairwise (↑P : Set ℕ) fun p q => p.Coprime q := by
    intro p hp₁ q hq hne
    exact (Nat.coprime_primes (hp p hp₁) (hp q hq)).mpr hne
  have hcard : J.card = ∏ p : P, (A p).card :=
    IntegerBoxSieve.card_jointResidues P id (fun p h => (hp p h).ne_zero) hP A
  have hbox : Fintype.card TestVariable = 15 := by decide
  have hprop : (J.card : ℚ) / (M : ℚ)^15 = ∏ p ∈ P, coprimeLocalProportion H p := by
    have hM : (M : ℚ)^15 = ∏ p : P, (p.val : ℚ)^15 := by
      simp only [M,Nat.cast_prod,Finset.prod_coe_sort,Finset.prod_pow]
    calc
      _ = ∏ p : P, ((A p).card : ℚ)/(p.val : ℚ)^15 := by
        rw [hcard,hM,Nat.cast_prod,Finset.prod_div_distrib]
      _ = ∏ p : P, coprimeLocalProportion H p := by
        apply Finset.prod_congr rfl
        intro p _
        rw [coprimeLocalProportion,dif_pos (hp p p.property)]
      _ = _ := Finset.prod_coe_sort P _
  have hpred : (fun s => IntegerBoxSieve.reduce M s ∈ J) =
      (fun s => ∀ p ∈ P, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s) := by
    funext s
    apply propext
    change IntegerBoxSieve.reduce (∏ p ∈ P, id p) s ∈ IntegerBoxSieve.jointResidues P id A ↔ _
    rw [IntegerBoxSieve.reduce_mem_jointResidues P id A s]
    constructor
    · intro h p hp'
      letI : NeZero p := ⟨(hp p hp').ne_zero⟩
      exact (mem_goodResidues_reduce H p s).mp (h ⟨p,hp'⟩)
    · intro h p
      exact (mem_goodResidues_reduce H p s).mpr (h p p.property)
  have hcount := IntegerBoxSieve.residue_classes_positive_proportion M J N hN
  rw [hbox,hpred] at hcount
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,mul_comm (2 ^ 15 : ℚ),← div_div,hprop] at hcount
  have hboxes : IntegerBoxSieve.box TestVariable N = minimumIntegerBox N := by
    ext s
    rw [IntegerBoxSieve.mem_box]
    simp only [minimumIntegerBox,Fintype.mem_piFinset,Finset.mem_Icc]
  simpa only [IntegerBoxSieve.boxCount,minimumBoxCount,hboxes] using hcount

/-- The finite-field estimate used in the coprime-value sieve. At each
prime the local loss is at most a fixed constant divided by its square. -/
def CoprimeLocalLossBound (H : Fin 4 → MvPolynomial TestVariable ℤ) : Prop :=
  ∃ C : ℚ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → 1-coprimeLocalProportion H p ≤ C/(p : ℚ)^2

/-- The assignments modulo a positive modulus where all coordinates vanish. -/
noncomputable def coprimeBadResidues
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (p : ℕ) [NeZero p] :
    Finset (TestVariable → ZMod p) := by
  classical
  exact Finset.univ.filter fun x => ∀ j, (map (Int.castRingHom (ZMod p)) (H j)).eval x = 0

theorem coprime_local_loss_eq_bad_proportion
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (p : ℕ) [Fact p.Prime] :
    1 - coprimeLocalProportion H p = (coprimeBadResidues H p).card/(p : ℚ)^15 := by
  classical
  have hp : p.Prime := Fact.out
  have htotal : (MinimumCoprimeSieveAux_goodResidues H p).card + (coprimeBadResidues H p).card = p^15 := by
    simpa only [MinimumCoprimeSieveAux_goodResidues,coprimeBadResidues,not_exists,not_not,Finset.card_univ,Fintype.card_fun,
      ZMod.card,show Fintype.card TestVariable = 15 by decide] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : TestVariable → ZMod p => ∃ j, (map (Int.castRingHom (ZMod p)) (H j)).eval x ≠ 0))
  have htotalQ : (↑(MinimumCoprimeSieveAux_goodResidues H p).card : ℚ) + (coprimeBadResidues H p).card = (p : ℚ)^15 := by
    exact_mod_cast htotal
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hpow := pow_ne_zero 15 hpQ.ne'
  rw [coprimeLocalProportion,dif_pos hp]
  field_simp
  linarith

/-- A uniform elimination certificate at sufficiently large primes
suffices for the local loss estimate. The finitely many small primes
are absorbed into the constant. -/
theorem coprime_local_loss_of_elimination
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (B D : ℕ)
    (hcert : ∀ (p : ℕ) [Fact p.Prime], B < p →
      ∃ (e : (TestVariable → ZMod p) ≃ ((Fin 14 → ZMod p) × ZMod p))
        (E : MvPolynomial (Fin 14) (ZMod p))
        (A : Polynomial (MvPolynomial (Fin 14) (ZMod p))),
        E ≠ 0 ∧ (∀ u : Fin 14 → ZMod p, A.leadingCoeff.eval u ≠ 0) ∧
        E.totalDegree * A.natDegree ≤ D ∧
        ∀ x, (∀ j, (map (Int.castRingHom (ZMod p)) (H j)).eval x = 0) →
          E.eval (e x).1 = 0 ∧ (A.map (eval (e x).1)).eval (e x).2 = 0) :
    CoprimeLocalLossBound H := by
  classical
  refine ⟨(D : ℚ) + (B : ℚ)^2,by positivity,?_⟩
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  rw [coprimeLocalProportion,dif_pos hp]
  by_cases hB : B < p
  · obtain ⟨e,E,A,hE,hA,hD,hvanish⟩ := hcert p hB
    let bad := (Finset.univ : Finset (TestVariable → ZMod p)).filter fun x =>
      ∀ j, (map (Int.castRingHom (ZMod p)) (H j)).eval x = 0
    have hbad : ∀ z ∈ bad.map e.toEmbedding,
        E.eval z.1 = 0 ∧ (A.map (eval z.1)).eval z.2 = 0 := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      exact hvanish x (Finset.mem_filter.mp hx).2
    have hc := IntegerBoxSieve.card_mul_le_of_elimination E hE A hA _ hbad
    rw [Finset.card_map,ZMod.card] at hc
    have hc' : bad.card * p ≤ D * p^14 := hc.trans (Nat.mul_le_mul_right _ hD)
    have htotal : (MinimumCoprimeSieveAux_goodResidues H p).card + bad.card = p^15 := by
      simpa only [MinimumCoprimeSieveAux_goodResidues,bad,not_exists,not_not,Finset.card_univ,Fintype.card_fun,
        ZMod.card,show Fintype.card TestVariable = 15 by decide] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun x : TestVariable → ZMod p => ∃ j, (map (Int.castRingHom (ZMod p)) (H j)).eval x ≠ 0))
    have htotalQ : (↑(MinimumCoprimeSieveAux_goodResidues H p).card : ℚ) + bad.card = (p : ℚ)^15 := by
      exact_mod_cast htotal
    have hpow := pow_ne_zero 15 hpQ.ne'
    have hloss : 1 - (↑(MinimumCoprimeSieveAux_goodResidues H p).card : ℚ)/(p : ℚ)^15 = bad.card/(p : ℚ)^15 := by
      field_simp
      linarith
    rw [hloss]
    have hconst : (D : ℚ) ≤ (D : ℚ) + (B : ℚ)^2 := le_add_of_nonneg_right (sq_nonneg _)
    refine le_trans ?_ (div_le_div_of_nonneg_right hconst (sq_nonneg (p : ℚ)))
    apply (div_le_div_iff₀ (pow_pos hpQ _) (pow_pos hpQ _)).mpr
    have hcQ : (bad.card : ℚ) * (p : ℚ) ≤ (D : ℚ) * (p : ℚ)^14 := by exact_mod_cast hc'
    calc
      (bad.card : ℚ) * (p : ℚ)^2 = ((bad.card : ℚ) * p) * p := by ring
      _ ≤ ((D : ℚ) * (p : ℚ)^14) * p := mul_le_mul_of_nonneg_right hcQ hpQ.le
      _ = (D : ℚ) * (p : ℚ)^15 := by ring
  · have hpB : (p : ℚ) ≤ B := by exact_mod_cast Nat.le_of_not_gt hB
    have hsq : (p : ℚ)^2 ≤ (D : ℚ) + (B : ℚ)^2 := by
      exact (pow_le_pow_left₀ hpQ.le hpB _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have h₁ : (1 : ℚ) ≤ ((D : ℚ) + (B : ℚ)^2)/(p : ℚ)^2 :=
      (le_div_iff₀ (pow_pos hpQ _)).mpr (by simpa only [one_mul] using hsq)
    exact (sub_le_self _ (by positivity)).trans h₁

/-- The large-prime tail of the coprime-value sieve. A prime exceeding the
threshold divides all coordinates of only a small proportion of the box. -/
def CoprimeLargePrimeTail (H : Fin 4 → MvPolynomial TestVariable ℤ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ M N₀ : ℕ, ∀ N ≥ N₀,
    (minimumBoxCount (fun s => ∃ p : ℕ, M < p ∧ p.Prime ∧ ∀ j, (p : ℤ) ∣ (H j).eval s) N : ℚ) ≤
      ε * (minimumIntegerBox N).card

/-- The finite congruence counts and a uniform positive product reduce
the coprime-value density needed here to the local loss bound and the
large-prime tail. -/
theorem minimum_positive_coprime_density_of_sieve
    (H : Fin 4 → MvPolynomial TestVariable ℤ)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ s : TestVariable → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s)
    (hloss : CoprimeLocalLossBound H) (htail : CoprimeLargePrimeTail H) :
    MinimumPositiveBoxDensity (fun s => minimumPrimePrimitive (fun j => (H j).eval s)) := by
  classical
  obtain ⟨C,hC,hCbound⟩ := hloss
  have hloss' (p : ℕ) (_ : 0 < p) : 1-coprimeLocalProportion H p ≤ C/(p : ℚ)^2 := by
    by_cases hp : p.Prime
    · exact hCbound p hp
    · simpa [coprimeLocalProportion,hp] using (show (0 : ℚ) ≤ C/(p : ℚ)^2 by positivity)
  obtain ⟨δ,hδ,hprod⟩ := IntegerBoxSieve.uniform_product_lower_bound _
    (coprimeLocalProportion_pos_le_one H hlocal) C hC hloss'
  let b := δ / 2^15
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M,N₀,hN₀⟩ := htail (b/2) (by positivity)
  let P := (Finset.range (M+1)).filter Nat.Prime
  let q := ∏ p ∈ P, p
  let Good (s : TestVariable → ℤ) := minimumPrimePrimitive (fun j => (H j).eval s)
  let Small (s : TestVariable → ℤ) := ∀ p ∈ P, ∃ j, ¬ (p : ℤ) ∣ (H j).eval s
  let Tail (s : TestVariable → ℤ) := ∃ p : ℕ, M < p ∧ p.Prime ∧ ∀ j, (p : ℤ) ∣ (H j).eval s
  refine ⟨b/2,by positivity,max N₀ q,fun N hN => ?_⟩
  have hsize : b * (minimumIntegerBox N).card ≤ (minimumBoxCount Small N : ℚ) := by
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans
      (minimum_finite_prime_sieve_bound H P (fun p hp => (Finset.mem_filter.mp hp).2)
        N ((le_max_right _ _).trans hN))
    exact div_le_div_of_nonneg_right (hprod P) (by positivity)
  have htailN : (minimumBoxCount Tail N : ℚ) ≤ (b/2) * (minimumIntegerBox N).card :=
    hN₀ N ((le_max_left _ _).trans hN)
  have hsub : ∀ s, Small s → Good s ∨ Tail s := by
    intro s hs
    by_cases hg : Good s
    · exact Or.inl hg
    · unfold Good minimumPrimePrimitive at hg
      push Not at hg
      obtain ⟨p,hp,hbad⟩ := hg
      refine Or.inr ⟨p,?_ ,hp,hbad⟩
      by_contra! hle
      obtain ⟨j,hj⟩ := hs p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
      exact hj (hbad j)
  have hcard : minimumBoxCount Small N ≤ minimumBoxCount Good N + minimumBoxCount Tail N := by
    unfold minimumBoxCount
    refine (Finset.card_le_card (show @Finset.filter _ Small (Classical.decPred _) (minimumIntegerBox N) ⊆
      (minimumIntegerBox N).filter Good ∪ (minimumIntegerBox N).filter Tail from ?_)).trans
      (Finset.card_union_le _ _)
    intro s hs
    simp only [Finset.mem_filter,Finset.mem_union] at hs ⊢
    exact (hsub s hs.2).elim (fun h => Or.inl ⟨hs.1,h⟩) (fun h => Or.inr ⟨hs.1,h⟩)
  have hcardQ : (minimumBoxCount Small N : ℚ) ≤ minimumBoxCount Good N + minimumBoxCount Tail N := by
    exact_mod_cast hcard
  change (b/2) * (minimumIntegerBox N).card ≤ (minimumBoxCount Good N : ℚ)
  linarith

/-- The two sieve estimates imply the density input in the sharp
parameter count. The estimates need only be proved for nonzero tuples
without a common nonconstant rational polynomial divisor. -/
theorem minimum_coprime_value_density_of_sieve
    (hest : ∀ H : Fin 4 → MvPolynomial TestVariable ℤ,
      (∀ j, H j ≠ 0) →
      (∀ p : MinimumOrdinaryPolynomial,
        (∀ j, p ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit p) →
      CoprimeLocalLossBound H ∧ CoprimeLargePrimeTail H) :
    MinimumCoprimeValueDensity := by
  intro H hH hcoprime hlocal
  obtain ⟨hloss,htail⟩ := hest H hH hcoprime
  exact minimum_positive_coprime_density_of_sieve H hlocal hloss htail

end FourCubes.Minimum

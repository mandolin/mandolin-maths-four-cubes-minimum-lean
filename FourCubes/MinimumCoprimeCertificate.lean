module

public import FourCubes.CoprimeEliminationCertificate
public import FourCubes.MinimumCoprimeModerateTail
public import FourCubes.LargePrimeFiber

@[expose] public section


namespace FourCubes.Minimum

open MvPolynomial IntegerBoxSieve

noncomputable def MinimumCoprimeCertificateAux_testVariableEquiv : TestVariable ≃ Fin 15 :=
  Fintype.equivFinOfCardEq (by decide)

private theorem map_test_rename {R : Type*} [CommRing R] (g : ℤ →+* R)
    (P : MvPolynomial TestVariable ℤ) :
    map g (rename MinimumCoprimeCertificateAux_testVariableEquiv P) = rename MinimumCoprimeCertificateAux_testVariableEquiv (map g P) :=
  map_rename g MinimumCoprimeCertificateAux_testVariableEquiv P

private theorem certificate_for_test_polynomials
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    Nonempty (EliminationCertificate (fun j => rename MinimumCoprimeCertificateAux_testVariableEquiv (H j)) 0) := by
  let e := renameEquiv ℚ MinimumCoprimeCertificateAux_testVariableEquiv
  apply exists_eliminationCertificate
  · exact (map_ne_zero_iff _ (rename_injective _ MinimumCoprimeCertificateAux_testVariableEquiv.injective)).mpr hzero
  · intro d h
    have hdiv (j : Fin 4) : e.symm d ∣ map (algebraMap ℤ ℚ) (H j) := by
      have hj := h j
      rw [map_test_rename] at hj
      have he := map_dvd e.symm hj
      change e.symm d ∣ e.symm (e (map (algebraMap ℤ ℚ) (H j))) at he
      simpa only [AlgEquiv.symm_apply_apply] using he
    simpa only [AlgEquiv.apply_symm_apply] using (hcoprime _ hdiv).map e

private theorem intCast_ne_zero_of_natAbs_lt {p : ℕ} {a : ℤ} (ha : a ≠ 0)
    (hp : a.natAbs < p) : (a : ZMod p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt hp) (by simpa only [Int.natAbs_natCast] using
    Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) ha)

/-- The local bad proportion is bounded by `C / p²` for every prime
when the four coordinates have no common nonconstant rational factor. -/
theorem coprime_local_loss_of_no_common_factor
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    CoprimeLocalLossBound H := by
  classical
  obtain ⟨C₀⟩ := certificate_for_test_polynomials H hzero hcoprime
  let E := C₀.eliminant
  let A := shearedPolynomial C₀.direction (rename MinimumCoprimeCertificateAux_testVariableEquiv (H 0))
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero C₀.eliminant_ne
  let B := max (E.coeff m).natAbs C₀.leadingConstant.natAbs
  refine coprime_local_loss_of_elimination H B (E.totalDegree * A.natDegree) ?_
  intro p _ hp
  let g := Int.castRingHom (ZMod p)
  let c : Fin 14 → ZMod p := fun i => g (C₀.direction i)
  let e := (Equiv.arrowCongr MinimumCoprimeCertificateAux_testVariableEquiv (Equiv.refl (ZMod p))).trans (shearAssignment c)
  have he : map g E ≠ 0 := by
    intro he
    have hz := congrArg (fun q : MvPolynomial (Fin 14) (ZMod p) => q.coeff m) he
    rw [coeff_map,MvPolynomial.coeff_zero] at hz
    exact (intCast_ne_zero_of_natAbs_lt hm ((le_max_left _ _).trans_lt hp)) hz
  have ha : g C₀.leadingConstant ≠ 0 :=
    intCast_ne_zero_of_natAbs_lt C₀.leadingConstant_ne ((le_max_right _ _).trans_lt hp)
  have hl : A.leadingCoeff = C C₀.leadingConstant := C₀.leadingCoeff_eq
  have hmapl : (map g) A.leadingCoeff ≠ 0 := by rw [hl,map_C]; exact C_ne_zero.mpr ha
  have hleading : (A.map (map g)).leadingCoeff = C (g C₀.leadingConstant) := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hmapl,hl,map_C]
  have hEdeg : (map g E).totalDegree ≤ E.totalDegree :=
    Finset.sup_mono (support_map_subset g E)
  refine ⟨e,map g E,A.map (map g),he,fun u => ?_,
    Nat.mul_le_mul hEdeg Polynomial.natDegree_map_le,?_⟩
  · simpa only [hleading,eval_C] using ha
  · intro x hx
    have hpnt : Fin.cases (e x).2 (fun i => (e x).1 i + c i*(e x).2) =
        x ∘ MinimumCoprimeCertificateAux_testVariableEquiv.symm := (shearAssignment c).left_inv (x ∘ MinimumCoprimeCertificateAux_testVariableEquiv.symm)
    have hroot (j : Fin 4) :
        (map g (rename MinimumCoprimeCertificateAux_testVariableEquiv (H j))).eval
          (Fin.cases (e x).2 (fun i => (e x).1 i + c i*(e x).2)) = 0 := by
      rw [hpnt,map_test_rename,eval_rename]
      simpa [Function.comp_def] using hx j
    refine ⟨C₀.eval_eliminant_of_common_zero g (e x).1 (e x).2 hroot,?_⟩
    rw [show A = shearedPolynomial C₀.direction (rename MinimumCoprimeCertificateAux_testVariableEquiv (H 0)) from rfl,
      shearedPolynomial_map,shearedPolynomial_eval]
    exact hroot 0

set_option maxHeartbeats 900000 in
/-- The primes larger than the side length contribute at most a fixed
constant times the fourteenth power of the side length. -/
theorem count_very_large_primes_le
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    ∃ C N₀ : ℕ, ∀ N ≥ N₀,
      minimumBoxCount (fun s => ∃ p : ℕ, 2*N+1 < p ∧ p.Prime ∧
        ∀ j, (p : ℤ) ∣ (H j).eval s) N ≤ C*(2*N+1)^14 := by
  classical
  obtain ⟨C₀⟩ := certificate_for_test_polynomials H hzero hcoprime
  let c := C₀.direction
  let E := C₀.eliminant
  let A := shearedPolynomial c (rename MinimumCoprimeCertificateAux_testVariableEquiv (H 0))
  let K : ℕ := 1 + ∑ i, (c i).natAbs
  let S : ℕ := ∑ m ∈ E.support, (E.coeff m).natAbs
  let k := E.totalDegree+1
  let C := (E.totalDegree + k*A.natDegree)*K^14
  refine ⟨C, max 1 (max (S*K^E.totalDegree) C₀.leadingConstant.natAbs),fun N hN => ?_⟩
  let R := K*N
  let U := IntegerBoxSieve.box (Fin 14) R
  let U₀ := @Finset.filter _ (fun u => E.eval u = 0) (Classical.decPred _) U
  let U₁ := @Finset.filter _ (fun u => E.eval u ≠ 0) (Classical.decPred _) U
  let T := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let F (u : Fin 14 → ℤ) := A.map (eval u)
  let Fiber (u : Fin 14 → ℤ) : Finset ℤ := @Finset.filter _ (fun t =>
    ∃ p : ℕ, 2*N < p ∧ p.Prime ∧ (p : ℤ) ∣ E.eval u ∧ (p : ℤ) ∣ (F u).eval t)
    (Classical.decPred _) T
  let Bundle (u : Fin 14 → ℤ) := (Fiber u).map ⟨fun t => (u,t), fun _ _ h => (Prod.mk.inj h).2⟩
  let e := (Equiv.arrowCongr MinimumCoprimeCertificateAux_testVariableEquiv (Equiv.refl ℤ)).trans (shearAssignment c)
  have hK : 1 ≤ K := by simp [K]
  have hNR : N ≤ R := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hT : T.card = 2*N+1 := by
    rw [show T = Finset.Icc (-(N : ℤ)) (N : ℤ) from rfl,Int.card_Icc]
    omega
  have hNa : C₀.leadingConstant.natAbs ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : 0 < N := (le_max_left _ _).trans hN
  have hNs : S*K^E.totalDegree ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hcoord {x : ℤ} {B : ℕ} (h₀ : -(B : ℤ) ≤ x) (h₁ : x ≤ B) : x.natAbs ≤ B := by
    rcases Int.natAbs_eq x with h | h <;> omega
  have hu (u : Fin 14 → ℤ) (h : u ∈ U) (i : Fin 14) : (u i).natAbs ≤ R :=
    hcoord (IntegerBoxSieve.mem_box.mp h i).1 (IntegerBoxSieve.mem_box.mp h i).2
  have hF (u : Fin 14 → ℤ) : (F u).leadingCoeff = C₀.leadingConstant := by
    have ha : (eval u) A.leadingCoeff ≠ 0 := by
      rw [show A.leadingCoeff = MvPolynomial.C C₀.leadingConstant from C₀.leadingCoeff_eq,eval_C]
      exact C₀.leadingConstant_ne
    change (A.map (eval u)).leadingCoeff = _
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ ha,
      show A.leadingCoeff = MvPolynomial.C C₀.leadingConstant from C₀.leadingCoeff_eq,eval_C]
  have hBundle (u : Fin 14 → ℤ) (h : u ∈ U₁) : (Bundle u).card ≤ k*A.natDegree := by
    have ⟨hU,hE⟩ : u ∈ U ∧ E.eval u ≠ 0 :=
      (@Finset.mem_filter _ (fun u => E.eval u ≠ 0) (Classical.decPred _) _ _).mp h
    have hR' : R+1 ≤ K*(N+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have hgrowth : (E.eval u).natAbs ≤ (N+1)^k := by
      calc
        _ ≤ S*(R+1)^E.totalDegree := natAbs_eval_le_sum_coeff_mul_pow E u R (hu u hU)
        _ ≤ S*(K*(N+1))^E.totalDegree := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR' _)
        _ = (S*K^E.totalDegree)*(N+1)^E.totalDegree := by rw [mul_pow,mul_assoc]
        _ ≤ _ := by
          rw [show k = E.totalDegree+1 from rfl, pow_succ,mul_comm ((N+1)^E.totalDegree)]
          exact Nat.mul_le_mul_right _ (hNs.trans (Nat.le_succ _))
    have hf := card_largePrime_fiber_le (F u) (E.eval u) N k hNpos hE hgrowth
      (show (F u).leadingCoeff.natAbs ≤ 2*N by rw [hF]; omega)
      (show (F u).leadingCoeff ≠ 0 by rw [hF]; exact C₀.leadingConstant_ne)
    have hdeg : (F u).natDegree ≤ A.natDegree := Polynomial.natDegree_map_le
    rw [show (Bundle u).card = (Fiber u).card from Finset.card_map _]
    exact hf.trans (Nat.mul_le_mul_left _ hdeg)
  have hcount : minimumBoxCount (fun s => ∃ p : ℕ, 2*N+1 < p ∧ p.Prime ∧
        ∀ j, (p : ℤ) ∣ (H j).eval s) N ≤ ((U₀ ×ˢ T) ∪ U₁.biUnion Bundle).card := by
    unfold minimumBoxCount
    apply Finset.card_le_card_of_injOn e _ e.injective.injOn
    intro s hs
    obtain ⟨hs,p,hp,hprime,hd⟩ := Finset.mem_filter.mp hs
    have hs' (i : TestVariable) : -(N : ℤ) ≤ s i ∧ s i ≤ N := by
      simp only [minimumIntegerBox,Fintype.mem_piFinset,Finset.mem_Icc] at hs
      exact hs i
    let x := s ∘ MinimumCoprimeCertificateAux_testVariableEquiv.symm
    let u := (e s).1
    let t := (e s).2
    have ht : t ∈ T := Finset.mem_Icc.mpr (hs' (MinimumCoprimeCertificateAux_testVariableEquiv.symm 0))
    have hu' : u ∈ U := by
      apply IntegerBoxSieve.mem_box.mpr
      intro i
      have hx (j : Fin 15) : (x j).natAbs ≤ N := hcoord (hs' _).1 (hs' _).2
      have hc : (c i).natAbs ≤ ∑ j, (c j).natAbs :=
        Finset.single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have huci : (u i).natAbs ≤ R := by
        change (x i.succ - c i * x 0).natAbs ≤ R
        rw [sub_eq_add_neg]
        calc
          _ ≤ (x i.succ).natAbs + (-(c i*x 0)).natAbs := Int.natAbs_add_le _ _
          _ ≤ N+(∑ j, (c j).natAbs)*N := by
            rw [Int.natAbs_neg,Int.natAbs_mul]
            exact Nat.add_le_add (hx _) (Nat.mul_le_mul hc (hx _))
          _ = R := by rw [show R = (1+∑ j, (c j).natAbs)*N from rfl,Nat.add_mul,Nat.one_mul]
      rcases Int.natAbs_eq (u i) with h | h <;> omega
    by_cases he : E.eval u = 0
    · apply Finset.mem_union.mpr
      exact Or.inl (Finset.mem_product.mpr
        ⟨(@Finset.mem_filter _ (fun u => E.eval u = 0) (Classical.decPred _) _ _).mpr ⟨hu',he⟩,ht⟩)
    · have hpnt : Fin.cases t (fun i => u i + c i*t) = x := (shearAssignment c).left_inv x
      have hdiv (j : Fin 4) : (p : ℤ) ∣
          (rename MinimumCoprimeCertificateAux_testVariableEquiv (H j)).eval (Fin.cases t (fun i => u i + c i*t)) := by
        rw [hpnt,eval_rename]
        simpa [x,Function.comp_def] using hd j
      have htF : t ∈ Fiber u := by
        have hdt : (p : ℤ) ∣ (F u).eval t := by
          change (p : ℤ) ∣ ((shearedPolynomial c (rename MinimumCoprimeCertificateAux_testVariableEquiv (H 0))).map (eval u)).eval t
          rw [shearedPolynomial_eval]
          exact hdiv 0
        have hdE := C₀.dvd_eval_eliminant u t (p : ℤ) hdiv
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨ht,p,by omega,hprime,hdE,hdt⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨u,(@Finset.mem_filter _ (fun u => E.eval u ≠ 0) (Classical.decPred _) _ _).mpr ⟨hu',he⟩,
          Finset.mem_map.mpr ⟨t,htF,rfl⟩⟩))
  have hU₀ : U₀.card*(2*R+1) ≤ E.totalDegree*(2*R+1)^14 := by
    simpa only [U₀,U,boxCount_eq_filter_card] using zero_boxCount_mul_le E C₀.eliminant_ne R
  have hU₁ : U₁.card ≤ (2*R+1)^14 := by
    have hc : U₁.card ≤ U.card := Finset.card_le_card fun u hu' =>
      (@Finset.mem_filter _ (fun u => E.eval u ≠ 0) (Classical.decPred _) _ _).mp hu' |>.1
    simpa only [U,card_box,Fintype.card_fin] using hc
  calc
    _ ≤ ((U₀ ×ˢ T) ∪ U₁.biUnion Bundle).card := hcount
    _ ≤ U₀.card*(2*N+1) + U₁.card*(k*A.natDegree) := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_product,hT]
      exact Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ hBundle) _
    _ ≤ (E.totalDegree+k*A.natDegree)*(2*R+1)^14 := by
      rw [Nat.add_mul E.totalDegree (k*A.natDegree) ((2*R+1)^14)]
      have hside : 2*N+1 ≤ 2*R+1 := by omega
      exact Nat.add_le_add ((Nat.mul_le_mul_left _ hside).trans hU₀)
        (Nat.mul_le_mul_right _ hU₁ |>.trans_eq (Nat.mul_comm _ _))
    _ ≤ C*(2*N+1)^14 := by
      have hRL : 2*R+1 ≤ K*(2*N+1) := by
        calc
          2*R+1 = K*(2*N)+1 := by dsimp only [R]; ac_rfl
          _ ≤ K*(2*N)+K := Nat.add_le_add_left hK _
          _ = K*(2*N+1) := by rw [Nat.mul_add,Nat.mul_one]
      have := Nat.mul_le_mul_left (E.totalDegree+k*A.natDegree) (Nat.pow_le_pow_left hRL 14)
      simpa only [C,mul_pow,mul_assoc] using this

/-- Large-prime tails vanish for every tuple with no common nonconstant
rational factor. -/
theorem coprime_large_prime_tail_of_no_common_factor
    (H : Fin 4 → MvPolynomial TestVariable ℤ) (hzero : H 0 ≠ 0)
    (hcoprime : ∀ d : MinimumOrdinaryPolynomial,
      (∀ j, d ∣ map (algebraMap ℤ ℚ) (H j)) → IsUnit d) :
    CoprimeLargePrimeTail H := by
  classical
  obtain ⟨C,hC,hc⟩ := coprime_local_loss_of_no_common_factor H hzero hcoprime
  obtain ⟨D,N₁,hD⟩ := count_very_large_primes_le H hzero hcoprime
  intro ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt (2^15*C/(ε/2))
  obtain ⟨n,hn⟩ := exists_nat_gt ((D : ℚ)/(ε/2))
  let M := max 1 b
  refine ⟨M,max N₁ n,fun N hN => ?_⟩
  have hM : 0 < M := Nat.zero_lt_succ 0 |>.trans_le (le_max_left _ _)
  have hb' : 2^15*C/M ≤ ε/2 := by
    have hm : (0 : ℚ) < M := by exact_mod_cast hM
    have hbM : 2^15*C/(ε/2) ≤ M := hb.le.trans (by exact_mod_cast le_max_right 1 b)
    exact (div_le_iff₀ hm).mpr (by
      have := (div_le_iff₀ (by positivity : (0 : ℚ) < ε/2)).mp hbM
      linarith)
  have hL : (D : ℚ)/(ε/2) ≤ (2*N+1 : ℕ) := hn.le.trans (by
    exact_mod_cast (show n ≤ 2*N+1 from (le_max_right _ _).trans (hN.trans (by omega))))
  have hDQ : (D : ℚ) ≤ (ε/2)*(2*N+1 : ℕ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℚ) < ε/2)).mp hL
    simpa only [mul_comm] using this
  let Med (s : TestVariable → ℤ) := ∃ p : ℕ, M < p ∧ p ≤ 2*N+1 ∧ p.Prime ∧
    ∀ j, (p : ℤ) ∣ (H j).eval s
  let Large (s : TestVariable → ℤ) := ∃ p : ℕ, 2*N+1 < p ∧ p.Prime ∧
    ∀ j, (p : ℤ) ∣ (H j).eval s
  let Tail (s : TestVariable → ℤ) := ∃ p : ℕ, M < p ∧ p.Prime ∧
    ∀ j, (p : ℤ) ∣ (H j).eval s
  have hmed : (minimumBoxCount Med N : ℚ) ≤ (ε/2)*(minimumIntegerBox N).card :=
    (count_moderate_primes_le H C hC hc M N hM).trans (mul_le_mul_of_nonneg_right hb' (by positivity))
  have hlarge : (minimumBoxCount Large N : ℚ) ≤ (ε/2)*(minimumIntegerBox N).card := by
    have h₁ : (minimumBoxCount Large N : ℚ) ≤ (D : ℚ)*((2*N+1 : ℕ) : ℚ)^14 := by
      exact_mod_cast hD N ((le_max_left _ _).trans hN)
    rw [minimum_integer_box_card,Nat.cast_pow]
    refine h₁.trans ?_
    calc
      _ ≤ ((ε/2)*(2*N+1 : ℕ))*((2*N+1 : ℕ) : ℚ)^14 := mul_le_mul_of_nonneg_right hDQ (by positivity)
      _ = _ := by ring
  have hsplit : minimumBoxCount Tail N ≤ minimumBoxCount Med N + minimumBoxCount Large N := by
    unfold minimumBoxCount
    refine (Finset.card_le_card
      (show @Finset.filter _ Tail (Classical.decPred _) (minimumIntegerBox N) ⊆
          (minimumIntegerBox N).filter Med ∪ (minimumIntegerBox N).filter Large from ?_)).trans
      (Finset.card_union_le _ _)
    intro s hs
    obtain ⟨hbox,p,hmp,hp,hd⟩ := Finset.mem_filter.mp hs
    simp only [Finset.mem_union,Finset.mem_filter]
    by_cases hpn : p ≤ 2*N+1
    · exact Or.inl ⟨hbox,p,hmp,hpn,hp,hd⟩
    · exact Or.inr ⟨hbox,p,lt_of_not_ge hpn,hp,hd⟩
  have hsplitQ : (minimumBoxCount Tail N : ℚ) ≤ minimumBoxCount Med N + minimumBoxCount Large N := by
    exact_mod_cast hsplit
  exact hsplitQ.trans (by linarith [hmed,hlarge])

/-- The coprime-value input of the minimum-parameter proof, derived
from integral elimination and the centered-box sieve. -/
theorem minimum_coprime_value_density : MinimumCoprimeValueDensity := by
  apply minimum_coprime_value_density_of_sieve
  intro H hzero hcoprime
  exact ⟨coprime_local_loss_of_no_common_factor H (hzero 0) hcoprime,
    coprime_large_prime_tail_of_no_common_factor H (hzero 0) hcoprime⟩

end FourCubes.Minimum

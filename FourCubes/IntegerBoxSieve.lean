module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section

namespace IntegerBoxSieve

/-- Integer assignments in the centered box of radius `N`. -/
noncomputable def box (σ : Type*) [Fintype σ] (N : ℕ) : Finset (σ → ℤ) := by
  classical
  exact Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem mem_box {σ : Type*} [Fintype σ] {s : σ → ℤ} {N : ℕ} :
    s ∈ box σ N ↔ ∀ i, -(N : ℤ) ≤ s i ∧ s i ≤ (N : ℤ) := by
  classical
  simp only [box,Fintype.mem_piFinset,Finset.mem_Icc]

theorem card_box (σ : Type*) [Fintype σ] (N : ℕ) :
    (box σ N).card = (2*N+1)^Fintype.card σ := by
  classical
  have h : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2*N+1 := by
    rw [Int.card_Icc]
    omega
  simp [box,h]

/-- Count the integer points in a centered box satisfying a predicate. -/
noncomputable def boxCount {σ : Type*} [Fintype σ] (P : (σ → ℤ) → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((box σ N).filter P).card

theorem boxCount_eq_filter_card {σ : Type*} [Fintype σ] (P : (σ → ℤ) → Prop) (N : ℕ) :
    boxCount P N = (@Finset.filter _ P (Classical.decPred _) (box σ N)).card := by
  unfold boxCount
  rfl

/-- The residue coordinates of an integer assignment. -/
def reduce {σ : Type*} (m : ℕ) (s : σ → ℤ) : σ → ZMod m := fun i => s i

/-- Each residue occurs in each complete block of length `m` in the
coordinate interval. The incomplete blocks may be discarded. -/
theorem card_mul_div_pow_le_boxCount {σ : Type*} [Fintype σ] (m : ℕ) [NeZero m]
    (A : Finset (σ → ZMod m)) (N : ℕ) :
    A.card * ((2*N+1)/m)^Fintype.card σ ≤ boxCount (fun s => reduce m s ∈ A) N := by
  classical
  let q := (2*N+1)/m
  let F (z : (σ → ZMod m) × (σ → Fin q)) (i : σ) : ℤ :=
    (m : ℤ)*(z.2 i).val + (z.1 i + (N : ZMod m)).val - (N : ℤ)
  have hred (z : (σ → ZMod m) × (σ → Fin q)) : reduce m (F z) = z.1 := by
    funext i
    simp [reduce,F,ZMod.natCast_val]
  have hfit (z : (σ → ZMod m) × (σ → Fin q)) : F z ∈ box σ N := by
    apply mem_box.mpr
    intro i
    have hk : m*((z.2 i).val+1) ≤ 2*N+1 :=
      (Nat.mul_le_mul_left m (Nat.succ_le_of_lt (z.2 i).isLt)).trans (Nat.mul_div_le _ _)
    have hval := ZMod.val_lt (z.1 i + (N : ZMod m))
    have hu : m*(z.2 i).val + (z.1 i + (N : ZMod m)).val < 2*N+1 :=
      (Nat.add_lt_add_left hval _).trans_le (by rwa [← Nat.mul_succ])
    have hu' : (m : ℤ)*(z.2 i).val + (z.1 i + (N : ZMod m)).val < (2*N+1 : ℕ) := by
      exact_mod_cast hu
    dsimp only [F]
    constructor
    · have hz : (0 : ℤ) ≤ (m : ℤ)*(z.2 i).val := by positivity
      omega
    · omega
  have hinj : Function.Injective F := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have hab : a = b := (hred _).symm.trans ((congrArg (reduce m) h).trans (hred _))
    subst b
    congr 1
    funext i
    have hi := congrFun h i
    dsimp only [F] at hi
    have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne m)
    have he : (m : ℤ)*(u i).val = (m : ℤ)*(v i).val := by omega
    apply Fin.ext
    exact_mod_cast (mul_left_cancel₀ hm he)
  have hcard : (A ×ˢ (Finset.univ : Finset (σ → Fin q))).card ≤
      (@Finset.filter _ (fun s => reduce m s ∈ A) (Classical.decPred _) (box σ N)).card := by
    apply Finset.card_le_card_of_injOn F
    · intro z hz
      simpa only [Finset.mem_coe,Finset.mem_filter,hred] using
        (show F z ∈ box σ N ∧ z.1 ∈ A from ⟨hfit z,(Finset.mem_product.mp hz).1⟩)
    · exact hinj.injOn
  simpa only [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,boxCount,q] using hcard

/-- A uniform lower bound on the proportion in boxes with side length at
least twice the modulus. -/
theorem residue_classes_positive_proportion {σ : Type*} [Fintype σ] (m : ℕ) [NeZero m]
    (A : Finset (σ → ZMod m)) (N : ℕ) (hN : m ≤ N) :
    ((A.card : ℚ) / ((2*m : ℕ) : ℚ)^Fintype.card σ) * (box σ N).card ≤
      (boxCount (fun s => reduce m s ∈ A) N : ℚ) := by
  let L := 2*N+1
  let q := L/m
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by dsimp [L]; omega)
  have hr : L % m < m := Nat.mod_lt _ hm
  have hmq : m ≤ m*q := by simpa using Nat.mul_le_mul_left m hq
  have hL : L ≤ 2*m*q := by
    have hd := Nat.mod_add_div L m
    change L % m + m*q = L at hd
    rw [Nat.mul_assoc]
    omega
  have hpos : 0 < (((2*m : ℕ) : ℚ)^Fintype.card σ) := by positivity
  have hbase : (L : ℚ) ≤ ((2*m : ℕ) : ℚ)*q := by exact_mod_cast hL
  have hpow : (L : ℚ)^Fintype.card σ ≤
      ((2*m : ℕ) : ℚ)^Fintype.card σ*(q : ℚ)^Fintype.card σ := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase _
  have hle : (L : ℚ)^Fintype.card σ / ((2*m : ℕ) : ℚ)^Fintype.card σ ≤
      (q : ℚ)^Fintype.card σ := (div_le_iff₀ hpos).mpr (by rwa [mul_comm])
  have hcount := card_mul_div_pow_le_boxCount m A N
  rw [card_box,Nat.cast_pow]
  change ((A.card : ℚ) / ((2*m : ℕ) : ℚ)^Fintype.card σ) * (L : ℚ)^Fintype.card σ ≤ _
  calc
    _ = (A.card : ℚ)*((L : ℚ)^Fintype.card σ / ((2*m : ℕ) : ℚ)^Fintype.card σ) := by
      dsimp only [L]
      ring
    _ ≤ (A.card : ℚ)*(q : ℚ)^Fintype.card σ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ _ := by exact_mod_cast hcount

/-- Upper bound obtained by recording the quotient of each shifted
coordinate as well as its residue. -/
theorem boxCount_le_card_mul_div_add_one_pow {σ : Type*} [Fintype σ] (m : ℕ)
    (A : Finset (σ → ZMod m)) (N : ℕ) :
    boxCount (fun s => reduce m s ∈ A) N ≤ A.card * ((2*N)/m+1)^Fintype.card σ := by
  classical
  let q := (2*N)/m+1
  let k (s : σ → ℤ) (i : σ) := (s i + (N : ℤ)).toNat
  let F (s : σ → ℤ) : (σ → ZMod m) × (σ → ℕ) := (reduce m s, fun i => k s i / m)
  let Q : Finset (σ → ℕ) := Fintype.piFinset fun _ => Finset.range q
  let B := @Finset.filter _ (fun s => reduce m s ∈ A) (Classical.decPred _) (box σ N)
  have hB (s : σ → ℤ) : s ∈ B ↔ s ∈ box σ N ∧ reduce m s ∈ A :=
    @Finset.mem_filter _ (fun s => reduce m s ∈ A) (Classical.decPred _) _ _
  have hk (s : σ → ℤ) (h : s ∈ box σ N) (i : σ) : (k s i : ℤ) = s i + N :=
    Int.toNat_of_nonneg (by have := (mem_box.mp h i).1; omega)
  have hmap : ∀ s ∈ B, F s ∈ A ×ˢ Q := by
    intro s hs
    obtain ⟨hbox,hred⟩ := (hB s).mp hs
    refine Finset.mem_product.mpr ⟨hred,Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩
    have hki : k s i ≤ 2*N := by
      have := (mem_box.mp hbox i).2
      have := hk s hbox i
      omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hki)
  have hinj : Set.InjOn F ↑B := by
    intro s hs t ht he
    funext i
    have hqs : k s i / m = k t i / m := congrFun (congrArg Prod.snd he) i
    have hred : (s i : ZMod m) = (t i : ZMod m) := congrFun (congrArg Prod.fst he) i
    have hs' := hk s ((hB s).mp hs).1 i
    have ht' := hk t ((hB t).mp ht).1 i
    have hshift : (k s i : ZMod m) = (k t i : ZMod m) := by
      have he : ((k s i : ℤ) : ZMod m) = ((k t i : ℤ) : ZMod m) := by
        rw [hs',ht',Int.cast_add,Int.cast_add,hred]
      simpa only [Int.cast_natCast] using he
    have hrs := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hshift
    have ha := Nat.mod_add_div (k s i) m
    have hb := Nat.mod_add_div (k t i) m
    rw [hqs,hrs] at ha
    omega
  have hc := Finset.card_le_card_of_injOn F hmap hinj
  simpa only [B,boxCount,Finset.card_product,Q,Fintype.card_piFinset,
    Finset.card_range,Finset.prod_const,Finset.card_univ,q] using hc

/-- Reduce a residue modulo a product at each of the indexed moduli. -/
def residueProjection {ι : Type*} (P : Finset ι) (m : ι → ℕ) :
    ZMod (∏ p ∈ P, m p) → ((p : P) → ZMod (m p)) :=
  fun a p => ZMod.castHom (Finset.dvd_prod_of_mem m p.property) _ a

/-- The residue projections for pairwise coprime moduli give the Chinese
remainder bijection. -/
theorem residueProjection_bijective {ι : Type*} (P : Finset ι) (m : ι → ℕ)
    (hm : ∀ p ∈ P, m p ≠ 0)
    (hc : Set.Pairwise (↑P : Set ι) fun p q => (m p).Coprime (m q)) :
    Function.Bijective (residueProjection P m) := by
  classical
  letI : NeZero (∏ p ∈ P, m p) := ⟨Finset.prod_ne_zero_iff.mpr hm⟩
  letI (p : P) : NeZero (m p) := ⟨hm p p.property⟩
  have hcard : Fintype.card (ZMod (∏ p ∈ P, m p)) =
      Fintype.card ((p : P) → ZMod (m p)) := by
    simp only [ZMod.card,Fintype.card_pi,Finset.prod_coe_sort]
  have hsurj : Function.Surjective (residueProjection P m) := by
    intro v
    let a (p : ι) := if hp : p ∈ P then (v ⟨p,hp⟩).val else 0
    let b := Nat.chineseRemainderOfFinset a m P hm hc
    refine ⟨(b.val : ZMod (∏ p ∈ P, m p)),?_⟩
    funext p
    change ZMod.castHom (Finset.dvd_prod_of_mem m p.property) _ (b.val : ZMod (∏ p ∈ P, m p)) = v p
    rw [map_natCast,← ZMod.natCast_zmod_val (v p)]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    simpa only [a,dif_pos p.property] using b.property p p.property
  exact ⟨hsurj.injective_of_finite (Fintype.equivOfCardEq hcard),hsurj⟩

/-- Residue vectors surviving all of the local predicates at the selected
moduli, considered as residue vectors modulo their product. -/
noncomputable def jointResidues {σ ι : Type*} [Fintype σ]
    (P : Finset ι) (m : ι → ℕ) [NeZero (∏ p ∈ P, m p)]
    (A : (p : P) → Finset (σ → ZMod (m p))) : Finset (σ → ZMod (∏ p ∈ P, m p)) := by
  classical
  exact Finset.univ.filter fun s => ∀ p, (fun j => residueProjection P m (s j) p) ∈ A p

theorem mem_jointResidues {σ ι : Type*} [Fintype σ]
    (P : Finset ι) (m : ι → ℕ) [NeZero (∏ p ∈ P, m p)]
    (A : (p : P) → Finset (σ → ZMod (m p))) (s : σ → ZMod (∏ p ∈ P, m p)) :
    s ∈ jointResidues P m A ↔ ∀ p, (fun j => residueProjection P m (s j) p) ∈ A p := by
  classical
  simp [jointResidues]

/-- The number of allowed residues for a finite sieve is the product of
the allowed local residue counts. -/
theorem card_jointResidues {σ ι : Type*} [Fintype σ]
    (P : Finset ι) (m : ι → ℕ) [NeZero (∏ p ∈ P, m p)]
    (hm : ∀ p ∈ P, m p ≠ 0)
    (hc : Set.Pairwise (↑P : Set ι) fun p q => (m p).Coprime (m q))
    (A : (p : P) → Finset (σ → ZMod (m p))) :
    (jointResidues P m A).card = ∏ p : P, (A p).card := by
  classical
  let e := Equiv.ofBijective (residueProjection P m) (residueProjection_bijective P m hm hc)
  let f : (σ → ZMod (∏ p ∈ P, m p)) ≃ ((p : P) → (σ → ZMod (m p))) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.piComm (fun (_ : σ) (p : P) => ZMod (m p)))
  rw [← Fintype.card_piFinset]
  exact Finset.card_bijective f f.bijective fun s => by
    rw [mem_jointResidues,Fintype.mem_piFinset]
    rfl

theorem reduce_mem_jointResidues {σ ι : Type*} [Fintype σ]
    (P : Finset ι) (m : ι → ℕ) [NeZero (∏ p ∈ P, m p)]
    (A : (p : P) → Finset (σ → ZMod (m p))) (s : σ → ℤ) :
    reduce (∏ p ∈ P, m p) s ∈ jointResidues P m A ↔ ∀ p, reduce (m p) s ∈ A p := by
  rw [mem_jointResidues]
  simp only [residueProjection,reduce,map_intCast]
  rfl

end IntegerBoxSieve

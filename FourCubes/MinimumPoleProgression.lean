module

public import FourCubes.MinimumPoleResidue
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section


namespace FourCubes.Minimum

open MvPolynomial

theorem eval_modEq_of_point_modEq {σ : Type*} (P : MvPolynomial σ ℤ)
    (n : ℕ) {a b : σ → ℤ} (h : ∀ i, a i ≡ b i [ZMOD (n : ℤ)]) :
    P.eval a ≡ P.eval b [ZMOD (n : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  let f := Int.castRingHom (ZMod n)
  have he (u : σ → ℤ) : ((P.eval u : ℤ) : ZMod n) =
      P.eval₂ f (fun i => (u i : ZMod n)) := by
    exact MvPolynomial.eval₂_comp (Int.castRingHom (ZMod n)) u P
  have hp : (fun i => (a i : ZMod n)) = fun i => (b i : ZMod n) :=
    funext (fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i))
  rw [he, he, hp]

private theorem adjoining_fresh_residue {σ : Type*} (M p : ℕ) (hp : p.Prime)
    (hfresh : ¬ p ∣ M) (r a : σ → ℤ) :
    ∃ r' : σ → ℤ, (∀ i, r' i ≡ r i [ZMOD (M : ℤ)]) ∧
      ∀ i, r' i ≡ a i [ZMOD (p : ℤ)] := by
  letI : Fact p.Prime := ⟨hp⟩
  let z (i : σ) : ZMod p := ((a i : ZMod p) - (r i : ZMod p)) / (M : ZMod p)
  let t (i : σ) : ℤ := (z i).val
  have hm : (M : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hfresh
  have ht (i : σ) : (t i : ZMod p) = z i := by
    simp only [t, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun i => r i + (M : ℤ)*t i, ?_, ?_⟩
  · intro i
    exact (Int.modEq_iff_add_fac.mpr ⟨t i,rfl⟩).symm
  · intro i
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ht, mul_comm (M : ZMod p)]
    simp [z, div_mul_cancel₀ _ hm]

/-- Fresh prime exclusions can be imposed successively without losing
the local witnesses for primitivity on the resulting progression. -/
theorem progression_avoids_of_fresh_residues {σ ι κ : Type*}
    (branches : Finset ι) (H : κ → MvPolynomial σ ℤ) (Bad : ι → (σ → ℤ) → Prop)
    (base r₀ : σ → ℤ) (N : ℕ) (hN : N ≠ 0)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval base)
    (h₀ : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j, ¬ (p : ℤ) ∣ (H j).eval r₀)
    (hlocal : ∀ b ∈ branches, ∀ m : ℕ, m ≠ 0 → ∃ (p : ℕ) (r : σ → ℤ) (j : κ),
      p.Prime ∧ ¬ p ∣ m ∧ ¬ (p : ℤ) ∣ (H j).eval r ∧
      ∀ s, (∀ i, s i ≡ r i [ZMOD (p : ℤ)]) → ¬ Bad b s) :
    ∃ (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ r₀ i [ZMOD (N : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + (M : ℤ)*t i)) ∧
      ∀ (t : σ → ℤ) b, b ∈ branches → ¬ Bad b (fun i => r i + (M : ℤ)*t i) := by
  classical
  let PropFor (B : Finset ι) : Prop :=
    ∃ (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ r₀ i [ZMOD (N : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → p ∣ M → ∃ j, ¬ (p : ℤ) ∣ (H j).eval r) ∧
      ∀ (s : σ → ℤ), (∀ i, s i ≡ r i [ZMOD (M : ℤ)]) →
        ∀ b ∈ B, ¬ Bad b s
  have inductionProof : ∀ B ⊆ branches, PropFor B := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨N,r₀,hN,dvd_rfl,fun _ => Int.ModEq.refl _,h₀,
        fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert b B hb ih =>
      intro hsub
      obtain ⟨M,r,hM,hNM,hr0,hgood,hreject⟩ := ih ((Finset.subset_insert b B).trans hsub)
      obtain ⟨p,a,j,hp,hfresh,hj,havoid⟩ := hlocal b (hsub (Finset.mem_insert_self b B)) M hM
      obtain ⟨r',hOld,hNew⟩ := adjoining_fresh_residue M p hp hfresh r a
      have castMdvd : (M : ℤ) ∣ ((M*p : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
      have castpdvd : (p : ℤ) ∣ ((M*p : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
      refine ⟨M*p,r',mul_ne_zero hM hp.ne_zero,hNM.trans (dvd_mul_right _ _),?_,?_,?_⟩
      · intro i
        exact ((hOld i).of_dvd (Int.natCast_dvd_natCast.mpr hNM)).trans (hr0 i)
      · intro q hq hqM
        rcases hq.dvd_mul.mp hqM with hqold | hqp
        · obtain ⟨k,hk⟩ := hgood q hq hqold
          have hm := eval_modEq_of_point_modEq (H k) q (fun i =>
            (hOld i).of_dvd (Int.natCast_dvd_natCast.mpr hqold))
          exact ⟨k,fun h => hk (Int.modEq_zero_iff_dvd.mp (hm.symm.trans h.modEq_zero_int))⟩
        · have hqp' : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
          subst q
          have hm := eval_modEq_of_point_modEq (H j) p hNew
          exact ⟨j,fun h => hj (Int.modEq_zero_iff_dvd.mp (hm.symm.trans h.modEq_zero_int))⟩
      · intro s hs k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact havoid s (fun i => ((hs i).of_dvd castpdvd).trans (hNew i))
        · exact hreject s (fun i => ((hs i).of_dvd castMdvd).trans (hOld i)) k hk
  obtain ⟨M,r,hM,hNM,hr0,hgood,hreject⟩ := inductionProof branches (by rfl)
  refine ⟨M,r,hM,hNM,hr0,no_fixed_prime_on_affine_progression H base r _ hbase
    (fun p hp hm => hgood p hp (Int.natCast_dvd_natCast.mp hm)),?_⟩
  intro t b hb
  exact hreject _ (fun i => (Int.modEq_iff_add_fac.mpr ⟨t i,rfl⟩).symm) b hb

/-- Finitely many inverse coordinates with fresh pole residues can all be
excluded on one affine progression inside the prescribed congruence class.
The progression still has no fixed common prime divisor of the test values. -/
theorem pole_progression_of_fresh_residues {σ ι κ : Type*}
    (branches : Finset ι) (H : κ → MvPolynomial σ ℤ)
    (num den : ι → MvPolynomial σ ℤ) (s₀ : σ → ℤ) (N : ℕ) (hN : N ≠ 0)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval s₀)
    (hlocal : ∀ b ∈ branches, ∀ m : ℕ, m ≠ 0 → ∃ (p : ℕ) (r : σ → ℤ) (j : κ),
      p.Prime ∧ ¬ p ∣ m ∧ (p : ℤ) ∣ (den b).eval r ∧
        ¬ (p : ℤ) ∣ (num b).eval r ∧ ¬ (p : ℤ) ∣ (H j).eval r) :
    ∃ (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ s₀ i [ZMOD (N : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + (M : ℤ)*t i)) ∧
      ∀ (t : σ → ℤ) b, b ∈ branches →
        ¬ ∃ u : ℤ, (num b).eval (fun i => r i + (M : ℤ)*t i) =
          (den b).eval (fun i => r i + (M : ℤ)*t i)*u := by
  refine progression_avoids_of_fresh_residues branches H
    (fun b s => ∃ u : ℤ, (num b).eval s = (den b).eval s*u) s₀ s₀ N hN hbase
    (fun p hp _ => hbase p hp) ?_
  intro b hb m hm
  obtain ⟨p,a,j,hp,hfresh,hden,hnum,hj⟩ := hlocal b hb m hm
  refine ⟨p,a,j,hp,hfresh,hj,fun s hpt => ?_⟩
  have hd := eval_modEq_of_point_modEq (den b) p hpt
  have hn := eval_modEq_of_point_modEq (num b) p hpt
  exact no_integral_coordinate_at_pole
    (Int.modEq_zero_iff_dvd.mp (hd.trans hden.modEq_zero_int))
    (fun h => hnum (Int.modEq_zero_iff_dvd.mp (hn.symm.trans h.modEq_zero_int)))

/-- Simultaneously exclude one nonpolynomial inverse coordinate from each
branch, retaining the initial congruence and the local primitivity conditions. -/
theorem pole_progression_of_nonpolynomial_branches {σ ι κ : Type*} [Fintype σ]
    (branches : Finset ι) (H : κ → MvPolynomial σ ℤ)
    (inverse : ι → FractionRing (MvPolynomial σ ℚ))
    (s₀ : σ → ℤ) (N : ℕ) (hN : N ≠ 0)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval s₀)
    (hH : ∀ p : MvPolynomial σ ℚ, Prime p → ∃ j, ¬ p ∣ map (algebraMap ℤ ℚ) (H j))
    (hpole : ∀ b ∈ branches, inverse b ∉ Set.range
      (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))) :
    ∃ (num den : ι → MvPolynomial σ ℤ) (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ s₀ i [ZMOD (N : ℤ)]) ∧
      (∀ b ∈ branches, den b ≠ 0 ∧
        algebraMap _ _ (map (algebraMap ℤ ℚ) (num b)) /
          algebraMap _ _ (map (algebraMap ℤ ℚ) (den b)) = inverse b) ∧
      (∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + (M : ℤ)*t i)) ∧
      ∀ (t : σ → ℤ) b, b ∈ branches →
        ¬ ∃ u : ℤ, (num b).eval (fun i => r i + (M : ℤ)*t i) =
          (den b).eval (fun i => r i + (M : ℤ)*t i)*u := by
  classical
  choose A B hB hfrac hlocal using fun b : branches =>
    rational_pole_has_integral_residues H hH (inverse b) (hpole b b.property)
  let num b := if h : b ∈ branches then A ⟨b,h⟩ else 0
  let den b := if h : b ∈ branches then B ⟨b,h⟩ else 0
  have hlocal' (b : ι) (hb : b ∈ branches) (m : ℕ) (hm : m ≠ 0) :
      ∃ (p : ℕ) (r : σ → ℤ) (j : κ), p.Prime ∧ ¬ p ∣ m ∧
        (p : ℤ) ∣ (den b).eval r ∧ ¬ (p : ℤ) ∣ (num b).eval r ∧ ¬ (p : ℤ) ∣ (H j).eval r := by
    simpa only [Int.natCast_dvd_natCast, num, den, dif_pos hb] using
      hlocal ⟨b,hb⟩ m (Int.natCast_ne_zero.mpr hm)
  obtain ⟨M,r,hM,hNM,hr,hfixed,havoid⟩ :=
    pole_progression_of_fresh_residues branches H num den s₀ N hN hbase hlocal'
  refine ⟨num,den,M,r,hM,hNM,hr,?_,hfixed,havoid⟩
  intro b hb
  simpa only [num, den, dif_pos hb] using And.intro (hB ⟨b,hb⟩) (hfrac ⟨b,hb⟩)

end FourCubes.Minimum

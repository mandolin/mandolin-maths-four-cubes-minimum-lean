module

public import FourCubes.MinimumDirection
public import FourCubes.MinimumPrimitiveLine
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

namespace FourCubes.Minimum

open Polynomial

/-- On an integer polynomial line, a Bézout constant restricts the
primitivity check to finitely many primes. Each may have a different
local witness; the CRT produces a whole primitive congruence class. -/
theorem primitive_progression_of_local_witnesses
    {ι : Type*} (indices : Finset ι) (H coeff : ι → ℤ[X])
    (N : ℤ) (hne : N ≠ 0)
    (hbez : ∑ j ∈ indices, coeff j * H j = C N)
    (hlocal : ∀ p ∈ N.natAbs.primeFactors, ∃ s : ℕ, ∃ j ∈ indices,
      ¬ (p : ℤ) ∣ (H j).eval s) :
    ∃ r : ℤ, ∀ t : ℤ, t ≡ r [ZMOD N] → ∀ g : ℤ, (∀ j ∈ indices, g ∣ (H j).eval t) → g ∣ 1 := by
  classical
  let primes := N.natAbs.primeFactors
  let residue (p : ℕ) : ℕ := if hp : p ∈ primes then (hlocal p hp).choose else 0
  have hc : Set.Pairwise (↑primes : Set ℕ) fun p q => p.Coprime q := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq
  let sol := Nat.chineseRemainderOfFinset residue id primes
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero) hc
  refine ⟨sol.val, fun t hclass g hg => ?_⟩
  have hN : g ∣ N := by
    have he : (∑ j ∈ indices, (coeff j).eval t * (H j).eval t) = N := by
      simpa only [map_sum, map_mul, coe_evalRingHom, eval_C] using congrArg (evalRingHom t) hbez
    rw [← he]
    exact Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (hg j hj) _
  have habs : g.natAbs = 1 := by
    by_contra h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    have hpg : (p : ℤ) ∣ g := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
    have hpN : p ∣ N.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (dvd_trans hpg hN))
    have hmem : p ∈ primes := hp.mem_primeFactors hpN (by simpa using hne)
    have hres : t ≡ (residue p : ℤ) [ZMOD (p : ℤ)] := by
      have hpNInt : (p : ℤ) ∣ N := dvd_trans hpg hN
      exact (hclass.of_dvd hpNInt).trans (Int.natCast_modEq_iff.mpr (sol.property p hmem))
    obtain ⟨j, hj, hnot⟩ : ∃ j ∈ indices, ¬ (p : ℤ) ∣ (H j).eval (residue p) := by
      simpa [residue, hmem] using (hlocal p hmem).choose_spec
    have hdiff := dvd_trans (Int.modEq_iff_dvd.mp hres)
      (sub_dvd_eval_sub (residue p : ℤ) t (H j))
    apply hnot
    have hsum := dvd_add hdiff (dvd_trans hpg (hg j hj))
    rwa [sub_add_cancel] at hsum
  have hgone : g = 1 ∨ g = -1 := by omega
  rcases hgone with rfl | rfl <;> simp

/-- Once simultaneous irreducible specializations have been furnished,
none of the higher-degree branches has even a rational inverse coordinate. -/
theorem no_rational_root_on_high_branches {ι : Type*}
    (branch : ι → Polynomial (Polynomial ℚ)) (t : ℤ)
    (hirr : ∀ i, Irreducible ((branch i).map (evalRingHom (t : ℚ))))
    (hdegree : ∀ i, 1 < ((branch i).map (evalRingHom (t : ℚ))).natDegree) :
    ∀ (i : ι) (x : ℚ), (branch i |>.map (evalRingHom (t : ℚ))).eval x ≠ 0 := by
  intro i x
  exact (hirr i).not_isRoot_of_natDegree_ne_one (ne_of_gt (hdegree i))


/-- A root-free modular specialization rules out rational roots at every
integer in its residue class, provided the branch polynomial is monic. -/
theorem no_rational_root_of_modular_specialization
    (P : Polynomial (Polynomial ℤ)) (hmonic : P.Monic) (p s : ℕ) (t : ℤ)
    (ht : t ≡ (s : ℤ) [ZMOD (p : ℤ)])
    (hroot : ∀ x : ZMod p,
      (P.map ((Int.castRingHom (ZMod p)).comp (evalRingHom (s : ℤ)))).eval x ≠ 0) :
    ∀ x : ℚ, aeval x (P.map (evalRingHom t)) ≠ 0 := by
  intro x hx
  obtain ⟨z, rfl, _⟩ := exists_integer_of_is_root_of_monic (hmonic.map _) hx
  rw [aeval_def, eval₂_at_apply] at hx
  have hz : (P.map (evalRingHom t)).eval z = 0 := by
    exact (algebraMap ℤ ℚ).injective_int (hx.trans (map_zero _).symm)
  let reduction := Int.castRingHom (ZMod p)
  have hcast : (t : ZMod p) = ((s : ℤ) : ZMod p) :=
    (ZMod.intCast_eq_intCast_iff t s p).mpr ht
  have hcoeff : reduction.comp (evalRingHom t) = reduction.comp (evalRingHom (s : ℤ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [reduction]
    · simpa [reduction] using hcast
  apply hroot (z : ZMod p)
  rw [← hcoeff, ← Polynomial.map_map]
  change ((P.map (evalRingHom t)).map reduction).eval (reduction z) = 0
  rw [eval_map_apply, hz, map_zero]

/-- Independent root-free modular witnesses give a progression that stays
inside the prescribed class and avoids every indexed branch at once. -/
theorem simultaneous_modular_branch_avoidance {ι : Type*}
    (branches : Finset ι) (P : ι → Polynomial (Polynomial ℤ))
    (p s : ι → ℕ) (N r : ℕ) (hN : N ≠ 0)
    (hcoprime : ∀ i ∈ branches, N.Coprime (p i))
    (hp : ∀ i ∈ branches, p i ≠ 0)
    (hc : Set.Pairwise (↑branches : Set ι) fun i j => (p i).Coprime (p j))
    (hm : ∀ i ∈ branches, (P i).Monic)
    (hroot : ∀ i ∈ branches, ∀ x : ZMod (p i),
      ((P i).map ((Int.castRingHom (ZMod (p i))).comp
        (evalRingHom (s i : ℤ)))).eval x ≠ 0) :
    ∃ t₀ : ℤ, ∀ t : ℤ, t ≡ t₀ [ZMOD (N : ℤ) * ∏ i ∈ branches, (p i : ℤ)] →
      t ≡ (r : ℤ) [ZMOD (N : ℤ)] ∧
        ∀ i ∈ branches, ∀ x : ℚ, aeval x ((P i).map (evalRingHom t)) ≠ 0 := by
  classical
  let indices := insert none (branches.image some)
  let modulus (i : Option ι) := i.elim N p
  let residue (i : Option ι) := i.elim r s
  have hn : ∀ i ∈ indices, modulus i ≠ 0 := by
    intro i hi
    cases i with
    | none => exact hN
    | some i => exact hp i (by simpa [indices] using hi)
  have hpair : Set.Pairwise (↑indices : Set (Option ι))
      fun i j => (modulus i).Coprime (modulus j) := by
    intro i hi j hj hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hcoprime _ (by simpa [indices] using hj)
    · exact (hcoprime _ (by simpa [indices] using hi)).symm
    · exact hc (by simpa [indices] using hi) (by simpa [indices] using hj)
        (fun e => hij (congrArg some e))
  let sol := Nat.chineseRemainderOfFinset residue modulus indices hn hpair
  refine ⟨sol.val, fun t ht => ⟨?_, ?_⟩⟩
  · exact (ht.of_dvd (dvd_mul_right _ _)).trans
      (Int.natCast_modEq_iff.mpr (sol.property none (by simp [indices])))
  · intro i hi
    have hdiv : (p i : ℤ) ∣ (N : ℤ) * ∏ j ∈ branches, (p j : ℤ) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (p j : ℤ)) hi) _
    have hres := Int.natCast_modEq_iff.mpr
      (sol.property (some i) (by simpa [indices] using hi))
    exact no_rational_root_of_modular_specialization (P i) (hm i hi) (p i) (s i) t
      ((ht.of_dvd hdiv).trans hres) (hroot i hi)


/-- The counting contradiction of Section 4. The density lower bound and
thin-set upper bound enter through the strict comparison on one finite box.
The pole congruences enter through the classification of surviving hits. -/
theorem polynomial_inverse_of_primitive_count
    {Point Branch : Type*} (box : Finset Point)
    (primitive bad : Point → Prop) [DecidablePred primitive] [DecidablePred bad]
    (hits : Branch → Point → Prop) (polynomialInverse : Branch → Prop)
    (hcount : (box.filter bad).card < (box.filter primitive).card)
    (hcover : ∀ s ∈ box, primitive s → ∃ b, hits b s)
    (hclassify : ∀ b s, s ∈ box → primitive s → hits b s →
      bad s ∨ polynomialInverse b) :
    ∃ b, polynomialInverse b := by
  by_contra h
  have hsub : box.filter primitive ⊆ box.filter bad := by
    intro s hs
    obtain ⟨hsBox, hsPrimitive⟩ := Finset.mem_filter.mp hs
    obtain ⟨b, hb⟩ := hcover s hsBox hsPrimitive
    have hsBad := (hclassify b s hsBox hsPrimitive hb).resolve_right
      (fun hpoly => h ⟨b, hpoly⟩)
    exact Finset.mem_filter.mpr ⟨hsBox, hsBad⟩
  exact (not_lt_of_ge (Finset.card_le_card hsub)) hcount

end FourCubes.Minimum

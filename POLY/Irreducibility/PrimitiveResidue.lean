/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Original author: Bastiaan J Braams.
Adapted from POLY.Irreducibility.Hilbert to preserve a specified nonzero residue.
-/
module

public import POLY.Irreducibility.Hilbert
public import POLY.Irreducibility.HilbertFrobenius
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

open MvPolynomial
open scoped NumberField

namespace POLY

/-- The Hilbert residue class can also satisfy a specified integral
polynomial nonvanishing condition modulo the fresh prime. -/
theorem hilbert_prime_avoiding_int_poly [NumberField.Chebotarev.DensityInputs ℚ] {n : ℕ}
    (Q : Polynomial (MvPolynomial (Fin n) ℚ)) (hQ : Q.Monic)
    (hirr : Irreducible Q) (hdeg : 1 < Q.natDegree)
    (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) (N : ℕ) (hN : N ≠ 0) :
    ∃ (p : ℕ) (a : Fin n → ℤ), p.Prime ∧ ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ G.eval a ∧
      ∀ (s : Fin n → ℤ), (∀ i, s i ≡ a i [ZMOD (p : ℤ)]) →
        ∀ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z ≠ 0 := by
  set A := 𝓞 ℚ
  let g := MvPolynomial.map (Int.castRingHom ℚ) G
  have hg : g ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hG
  obtain ⟨m,_,t₀,ht⟩ :=
    ((POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map_eval hirr (by omega)).and
      (POLY.MvPolynomial.holdsOnSubprogressions_eval_ne_zero hg)).holdsOnProgression
  obtain ⟨ht₀,hg₀⟩ := ht t₀ fun _ => Int.ModEq.refl _
  have hG₀ : G.eval t₀ ≠ 0 := by
    intro hz
    apply hg₀
    rw [show MvPolynomial.eval (fun i => (t₀ i : ℚ)) g = (G.eval t₀ : ℚ) from
      (MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp (Int.castRingHom ℚ) t₀ G).symm,
      hz,Int.cast_zero]
  obtain ⟨b,hb,hlift⟩ := POLY.MvPolynomial.exists_scaleRoots_mem_lifts Q hQ
  set a := algebraMap A ℚ b
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A ℚ)).mpr hb
  obtain ⟨P,hP,hPd,hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    ((Polynomial.monic_scaleRoots_iff _).mpr hQ)
  let F (s : Fin n → ℤ) : Polynomial A := P.map (eval fun i => (s i : A))
  have hFm (s : Fin n → ℤ) : (F s).Monic := hPm.map _
  have hF (s : Fin n → ℤ) : (F s).map (algebraMap A ℚ) =
      (Q.map (eval fun i => (s i : ℚ))).scaleRoots a := by
    have he : (algebraMap A ℚ).comp (eval fun i => (s i : A)) =
        (eval fun i => (s i : ℚ)).comp (MvPolynomial.map (algebraMap A ℚ)) := by
      ext <;> simp [A, map_intCast]
    dsimp only [F]
    rw [Polynomial.map_map,he,← Polynomial.map_map,hP,Polynomial.map_scaleRoots _ _ _
      (by simp [hQ.leadingCoeff]),eval_C]
  have hFd : 1 < (F t₀).natDegree := by
    change 1 < (P.map (eval fun i => (t₀ i : A))).natDegree
    rwa [hPm.natDegree_map,hPd,Polynomial.natDegree_scaleRoots]
  have hFi : Irreducible ((F t₀).map (algebraMap A ℚ)) := by
    rw [hF]
    exact POLY.Polynomial.irreducible_scaleRoots ht₀ ha
  obtain ⟨𝔭,hc𝔭,h𝔭⟩ := POLY.Polynomial.exists_notMem_forall_eval_notMem (hFm t₀) hFi hFd
    (c := (N : A) * (G.eval t₀ : A)) (mul_ne_zero (Nat.cast_ne_zero.mpr hN) (Int.cast_ne_zero.mpr hG₀))
  obtain ⟨p,hp,hp𝔭⟩ := POLY.exists_prime_natCast_mem (P := 𝔭.asIdeal)
    (n := Ideal.absNorm 𝔭.asIdeal) (by rw [Ne,Ideal.absNorm_eq_zero_iff]; exact 𝔭.ne_bot)
    (Ideal.absNorm_mem _)
  refine ⟨p,t₀,hp,?_,?_,fun t ht z hz => ?_⟩
  · rintro ⟨j,hj⟩
    apply hc𝔭
    rw [hj,Nat.cast_mul]
    exact 𝔭.asIdeal.mul_mem_right _ (𝔭.asIdeal.mul_mem_right _ hp𝔭)
  · rintro ⟨j,hj⟩
    apply hc𝔭
    rw [hj,Int.cast_mul,Int.cast_natCast]
    exact 𝔭.asIdeal.mul_mem_left _ (𝔭.asIdeal.mul_mem_right _ hp𝔭)
  have h1 : ((F t).map (algebraMap A ℚ)).IsRoot (a*z) := by
    rw [hF,Polynomial.IsRoot,Polynomial.eval]
    exact Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id ℚ) hz
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (⟨F t,hFm t,by rw [← Polynomial.eval_map]; exact h1⟩ : IsIntegral A (a*z))
  have hw0 : (F t).eval w = 0 := IsFractionRing.injective A ℚ (by
    rw [map_zero,← Polynomial.eval₂_at_apply,← Polynomial.eval_map,hw]
    exact h1)
  have he : (Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i => (t i : A)) =
      (Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i => (t₀ i : A)) := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp) fun i => ?_
    obtain ⟨k,hk⟩ := (ht i).symm.dvd
    simp only [RingHom.coe_comp,Function.comp_apply,eval_X,Ideal.Quotient.eq]
    rw [← Int.cast_sub,hk,Int.cast_mul,Int.cast_natCast]
    exact 𝔭.asIdeal.mul_mem_right _ hp𝔭
  have hkey (s : Fin n → ℤ) : Ideal.Quotient.mk 𝔭.asIdeal ((F s).eval w) =
      (P.map ((Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i => (s i : A)))).eval
        (Ideal.Quotient.mk 𝔭.asIdeal w) := by
    conv_rhs => rw [← Polynomial.map_map,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  refine h𝔭 w (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [hkey,← he,← hkey,hw0,map_zero]

end POLY

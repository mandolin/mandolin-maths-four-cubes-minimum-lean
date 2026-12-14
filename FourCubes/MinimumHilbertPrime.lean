module

public import FourCubes.MinimumStatementBridge
public import POLY.Irreducibility.PrimitiveResidue

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

/-- Schinzel's root exclusion, with one specified coordinate nonzero
modulo the new prime, in the variables of the four-cube test family. -/
theorem minimum_hilbert_prime_avoidance [NumberField.Chebotarev.DensityInputs ℚ] : MinimumHilbertPrimeAvoidance := by
  intro Q hmon hirr hdeg G hG N hN
  let e : TestVariable ≃ Fin 15 := Fintype.equivFinOfCardEq (by decide)
  let ρ := renameEquiv ℚ e
  let Q' := Q.map ρ.toRingHom
  let G' := rename e G
  have hd : Q'.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective ρ.injective _
  have hirr' : Irreducible Q' := hirr.map (Polynomial.mapEquiv ρ.toRingEquiv)
  have hg' : G' ≠ 0 := (map_ne_zero_iff (rename e) (rename_injective _ e.injective)).mpr hG
  obtain ⟨p,a,hp,hpn,hpa,hroots⟩ := POLY.hilbert_prime_avoiding_int_poly Q'
    (hmon.map _) hirr' (hd.symm ▸ hdeg) G' hg' N hN
  refine ⟨p,a ∘ e,hp,hpn,?_,fun s hs z => ?_⟩
  · simpa only [G',eval_rename] using hpa
  · let t : Fin 15 → ℤ := s ∘ e.symm
    have ht (i : Fin 15) : t i ≡ a i [ZMOD (p : ℤ)] := by
      simpa [t,Function.comp_def] using hs (e.symm i)
    have he : (eval (fun i => (t i : ℚ))).comp ρ.toRingHom =
        eval (fun i => (s i : ℚ)) := by
      apply RingHom.ext
      intro F
      change eval (fun i => (t i : ℚ)) (rename e F) = eval (fun i => (s i : ℚ)) F
      rw [eval_rename]
      simp [t,Function.comp_def]
    have hn := hroots t ht z
    rwa [show Q' = Q.map ρ.toRingHom from rfl,Polynomial.map_map,he] at hn

end FourCubes.Minimum

namespace FourCubesStatement

/-- The least arities of finite integer-valued polynomial covers of all
primitive and all integer solutions of the four-cube equation. -/
theorem sharp_parameters [NumberField.Chebotarev.DensityInputs ℚ] : SharpParameters :=
  FourCubes.Minimum.sharp_parameters_of_prime_avoidance FourCubes.Minimum.minimum_hilbert_prime_avoidance

end FourCubesStatement

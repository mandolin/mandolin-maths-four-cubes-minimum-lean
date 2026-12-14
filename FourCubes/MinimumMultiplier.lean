module

public import FourCubes.MinimumCoverVariants
public import FourCubes.MinimumInertNorm

@[expose] public section

namespace FourCubes.Minimum

open Eisenstein (norm)

private theorem five_prime : Prime (5 : ℤ) :=
  Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)

private theorem norm_five_dvd (r s : ℤ) (h : (5 : ℤ) ∣ norm r s) :
    (5 : ℤ) ∣ r ∧ (5 : ℤ) ∣ s := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hz : (r : ZMod 5)^2 - (r : ZMod 5)*(-(s : ZMod 5)) + (-(s : ZMod 5))^2 = 0 := by
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (norm r s) 5).mpr h
    push_cast [norm] at he
    linear_combination he
  obtain ⟨hr,hs⟩ := inert_eisenstein_norm_residue_zero 5 (by decide) _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd r 5).mp hr,
    (ZMod.intCast_zmod_eq_zero_iff_dvd s 5).mp (neg_eq_zero.mp hs)⟩

/-- Remove the greatest common power of five from a direction pair. -/
private theorem direction_remove_five (r s : ℤ) (h : norm r s ≠ 0) :
    ∃ a : ℕ, ∃ u v : ℤ, r = (5 : ℤ)^a*u ∧ s = (5 : ℤ)^a*v ∧ ¬ (5 : ℤ) ∣ norm u v := by
  let g : ℤ := Int.gcd r s
  have hg : g ≠ 0 := by
    intro he
    have hz : r = 0 ∧ s = 0 := Int.gcd_eq_zero_iff.mp (Int.natCast_eq_zero.mp he)
    exact h (by simp [norm,hz.1,hz.2])
  let a := multiplicity (5 : ℤ) g
  obtain ⟨k,hk,hk5⟩ := (Int.finiteMultiplicity_iff.mpr ⟨by decide,hg⟩ :
    FiniteMultiplicity (5 : ℤ) g).exists_eq_pow_mul_and_not_dvd
  have hga : (5 : ℤ)^a ∣ g := ⟨k,hk⟩
  obtain ⟨u,hu⟩ := hga.trans (Int.gcd_dvd_left r s)
  obtain ⟨v,hv⟩ := hga.trans (Int.gcd_dvd_right r s)
  refine ⟨a,u,v,hu,hv,fun hn => ?_⟩
  obtain ⟨hu5,hv5⟩ := norm_five_dvd u v hn
  have hr5 : (5 : ℤ)^a * 5 ∣ r := hu ▸ mul_dvd_mul (dvd_refl _) hu5
  have hs5 : (5 : ℤ)^a * 5 ∣ s := hv ▸ mul_dvd_mul (dvd_refl _) hv5
  have hd : (5 : ℤ)^a * 5 ∣ g := Int.dvd_coe_gcd hr5 hs5
  apply hk5
  rw [show g = (5 : ℤ)^a*k from hk,mul_dvd_mul_iff_left (by positivity)] at hd
  exact hd

def MinimumMultiplierAux_directionsScaled (q : Parameters ℤ) (m₁ m₂ m₃ : ℤ) : Parameters ℤ :=
  {q with
    r1 := m₁*q.r1, s1 := m₁*q.s1, r2 := m₂*q.r2, s2 := m₂*q.s2,
    r3 := m₃*q.r3, s3 := m₃*q.s3}

/-- The remaining cubic input after removing a product of direction scalars. -/
def MinimumMultiplierAux_reducedRecovery (q : Parameters ℤ) (m₁ m₂ m₃ : ℤ) : Triple ℤ :=
  let d := m₁*m₂*m₃*q.D
  let e₁ := m₂*m₃*q.d2*q.d3
  let e₂ := m₁*m₃*q.d1*q.d3
  let e₃ := m₁*m₂*q.d1*q.d2
  ⟨d*q.u+q.t*(e₁*q.r1+e₂*q.r2+e₃*q.r3),
   d*q.v+q.t*(e₁*q.s1+e₂*q.s2+e₃*q.r3),
   d*q.n+q.t*(e₂*(q.r2+q.s2)-e₃*q.s3)⟩

private theorem scaled_direction_formula (q : Parameters ℤ) (m₁ m₂ m₃ : ℤ)
    (hq : q.k = 1) (hm : m₁*m₂*m₃ ≠ 0) :
    (formula (MinimumMultiplierAux_directionsScaled q m₁ m₂ m₃)).scale q.D =
      (cubic (MinimumMultiplierAux_reducedRecovery q m₁ m₂ m₃)).scale (m₁*m₂*m₃) := by
  let p := MinimumMultiplierAux_directionsScaled q m₁ m₂ m₃
  let d := m₁*m₂*m₃
  let T := MinimumMultiplierAux_reducedRecovery q m₁ m₂ m₃
  have hD : p.D = d^2*q.D := by
    simp only [p,d,MinimumMultiplierAux_directionsScaled,Parameters.D,Parameters.d1,Parameters.d2,Parameters.d3,norm]
    ring
  have hR : recoveryVector p = ⟨d*T.a,d*T.b,d*T.c⟩ := by
    simp only [p,d,T,MinimumMultiplierAux_directionsScaled,recoveryVector,MinimumMultiplierAux_reducedRecovery,Parameters.D,
      Parameters.d1,Parameters.d2,Parameters.d3,norm,Triple.mk.injEq]
    exact ⟨by ring,by ring,by ring⟩
  apply Quadruple.scale_injective (pow_ne_zero 2 hm)
  rw [Quadruple.scale_scale,Quadruple.scale_scale,← hD,formula_mul_D,hR,cubic_scale]
  have hk : p.k = 1 := hq
  rw [Quadruple.scale_scale,hk,one_mul,← pow_succ]

private theorem cubic_sum_coordinates {R : Type*} [CommRing R] (T : Triple R) :
    minimumTotalSum (cubic T) = -3*(T.a-T.b)*T.c*(T.a+T.b-T.c) := by
  simp only [minimumTotalSum,cubic]
  ring

private theorem cubic_zero_mod_five :
    ∀ a b c : ZMod 5, let q := cubic (⟨a,b,c⟩ : Triple (ZMod 5))
      q.x = 0 → q.y = 0 → q.z = 0 → q.w = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide

private theorem cubic_five_divisibility (T : Triple ℤ)
    (hx : (5 : ℤ) ∣ (cubic T).x) (hy : (5 : ℤ) ∣ (cubic T).y)
    (hz : (5 : ℤ) ∣ (cubic T).z) (hw : (5 : ℤ) ∣ (cubic T).w) :
    (5 : ℤ) ∣ T.a ∧ (5 : ℤ) ∣ T.b ∧ (5 : ℤ) ∣ T.c := by
  let V : Triple (ZMod 5) := ⟨T.a,T.b,T.c⟩
  have he : (cubic T).map (Int.castRingHom (ZMod 5)) = cubic V := by
    ext <;> simp [V,Quadruple.map,cubic]
  have hs := cubic_zero_mod_five V.a V.b V.c (by
    rw [← show (cubic T).map (Int.castRingHom (ZMod 5)) = _ from he]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx) (by
    rw [← show (cubic T).map (Int.castRingHom (ZMod 5)) = _ from he]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hy) (by
    rw [← show (cubic T).map (Int.castRingHom (ZMod 5)) = _ from he]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz) (by
    rw [← show (cubic T).map (Int.castRingHom (ZMod 5)) = _ from he]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hw)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hs.2.2⟩

private theorem cubic_sum_twentyfive (T : Triple ℤ) (ha : (5 : ℤ) ∣ T.a)
    (hb : (5 : ℤ) ∣ T.b) (hc : (5 : ℤ) ∣ T.c) : (25 : ℤ) ∣ minimumTotalSum (cubic T) := by
  have h : (25 : ℤ) ∣ (T.a-T.b)*T.c := mul_dvd_mul (dvd_sub ha hb) hc
  rw [cubic_sum_coordinates,show -3*(T.a-T.b)*T.c*(T.a+T.b-T.c) =
    ((T.a-T.b)*T.c)*(-3*(T.a+T.b-T.c)) by ring]
  exact dvd_mul_of_dvd_left h _

private theorem cubic_sum_five (T : Triple ℤ)
    (h : (5 : ℤ) ∣ T.c ∨ (5 : ℤ) ∣ T.a+T.b-T.c ∨ (5 : ℤ) ∣ T.a-T.b) :
    (5 : ℤ) ∣ minimumTotalSum (cubic T) := by
  rw [cubic_sum_coordinates]
  rcases h with h | h | h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  · exact dvd_mul_of_dvd_right h _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _

private theorem reduced_recovery_first_five (q : Parameters ℤ) :
    (5 : ℤ) ∣ (MinimumMultiplierAux_reducedRecovery q 5 1 1).c := by
  refine ⟨q.D*q.n+q.t*(q.d1*q.d3*(q.r2+q.s2)-q.d1*q.d2*q.s3),?_⟩
  dsimp [MinimumMultiplierAux_reducedRecovery]
  ring

private theorem reduced_recovery_second_five (q : Parameters ℤ) :
    let T := MinimumMultiplierAux_reducedRecovery q 1 5 1
    (5 : ℤ) ∣ T.a+T.b-T.c := by
  refine ⟨q.D*(q.u+q.v-q.n)+q.t*(q.d2*q.d3*(q.r1+q.s1)+q.d1*q.d2*(2*q.r3+q.s3)),?_⟩
  dsimp [MinimumMultiplierAux_reducedRecovery]
  ring

private theorem reduced_recovery_third_five (q : Parameters ℤ) :
    let T := MinimumMultiplierAux_reducedRecovery q 1 1 5
    (5 : ℤ) ∣ T.a-T.b := by
  refine ⟨q.D*(q.u-q.v)+q.t*(q.d2*q.d3*(q.r1-q.s1)+q.d1*q.d3*(q.r2-q.s2)),?_⟩
  dsimp [MinimumMultiplierAux_reducedRecovery]
  ring

/-- The v1.1 obstruction for the ten-parameter formula: when all
coordinates are multiples of five, their sum is a multiple of 25. -/
theorem unit_formula_five_obstruction (p : Parameters ℤ) (hk : p.k = 1)
    (hx : (5 : ℤ) ∣ (formula p).x) (hy : (5 : ℤ) ∣ (formula p).y)
    (hz : (5 : ℤ) ∣ (formula p).z) (hw : (5 : ℤ) ∣ (formula p).w) :
    (25 : ℤ) ∣ minimumTotalSum (formula p) := by
  by_cases hD : p.D = 0
  · simp [formula_of_zero_D p hD,minimumTotalSum]
  have h1 : p.d1 ≠ 0 := fun h => hD (by simp [Parameters.D,h])
  have h2 : p.d2 ≠ 0 := fun h => hD (by simp [Parameters.D,h])
  have h3 : p.d3 ≠ 0 := fun h => hD (by simp [Parameters.D,h])
  obtain ⟨a,r₁,s₁,hr₁,hs₁,hq1⟩ := direction_remove_five p.r1 p.s1 h1
  obtain ⟨b,r₂,s₂,hr₂,hs₂,hq2⟩ := direction_remove_five p.r2 p.s2 h2
  obtain ⟨c,r₃,s₃,hr₃,hs₃,hq3⟩ := direction_remove_five p.r3 p.s3 h3
  let q := {p with r1 := r₁, s1 := s₁, r2 := r₂, s2 := s₂, r3 := r₃, s3 := s₃}
  let m₁ := (5 : ℤ)^a
  let m₂ := (5 : ℤ)^b
  let m₃ := (5 : ℤ)^c
  let S := m₁*m₂*m₃
  let T := MinimumMultiplierAux_reducedRecovery q m₁ m₂ m₃
  have hp : MinimumMultiplierAux_directionsScaled q m₁ m₂ m₃ = p := by
    ext <;> first | rfl | exact hr₁.symm | exact hs₁.symm | exact hr₂.symm | exact hs₂.symm |
      exact hr₃.symm | exact hs₃.symm
  have hqD : ¬ (5 : ℤ) ∣ q.D := by
    intro h
    rcases five_prime.dvd_mul.mp h with h | h
    · exact (five_prime.dvd_mul.mp h).elim hq1 hq2
    · exact hq3 h
  have hquad : (formula p).scale q.D = (cubic T).scale S := by
    simpa only [hp] using scaled_direction_formula q m₁ m₂ m₃ hk (by dsimp [m₁,m₂,m₃]; positivity)
  have hsum : q.D*minimumTotalSum (formula p) = S*minimumTotalSum (cubic T) := by
    simpa only [minimumTotalSum,Quadruple.scale,mul_add] using congrArg minimumTotalSum hquad
  have hrel : IsRelPrime (25 : ℤ) q.D :=
    (five_prime.irreducible.isRelPrime_iff_not_dvd.mpr hqD).pow_left (m := 2)
  apply hrel.dvd_of_dvd_mul_left
  rw [hsum]
  have hS : S = (5 : ℤ)^(a+b+c) := by simp only [S,m₁,m₂,m₃,pow_add]
  by_cases hn : 2 ≤ a+b+c
  · exact dvd_mul_of_dvd_left (hS ▸ pow_dvd_pow _ hn) _
  · have hcases : a+b+c = 0 ∨ a+b+c = 1 := by omega
    rcases hcases with h0 | h1
    · have hS1 : S = 1 := by rw [hS,h0,pow_zero]
      have hval := cubic_five_divisibility T
        (by rw [← show q.D*(formula p).x = (cubic T).x from by
          simpa only [Quadruple.scale,hS1,one_mul] using congrArg Quadruple.x hquad]
            exact dvd_mul_of_dvd_right hx _)
        (by rw [← show q.D*(formula p).y = (cubic T).y from by
          simpa only [Quadruple.scale,hS1,one_mul] using congrArg Quadruple.y hquad]
            exact dvd_mul_of_dvd_right hy _)
        (by rw [← show q.D*(formula p).z = (cubic T).z from by
          simpa only [Quadruple.scale,hS1,one_mul] using congrArg Quadruple.z hquad]
            exact dvd_mul_of_dvd_right hz _)
        (by rw [← show q.D*(formula p).w = (cubic T).w from by
          simpa only [Quadruple.scale,hS1,one_mul] using congrArg Quadruple.w hquad]
            exact dvd_mul_of_dvd_right hw _)
      exact dvd_mul_of_dvd_right (cubic_sum_twentyfive T hval.1 hval.2.1 hval.2.2) _
    · have hS5 : S = 5 := by rw [hS,h1,pow_one]
      have hpowers : (a=1 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1) := by omega
      have hside : (5 : ℤ) ∣ T.c ∨ (5 : ℤ) ∣ T.a+T.b-T.c ∨ (5 : ℤ) ∣ T.a-T.b := by
        rcases hpowers with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
        · exact Or.inl (by simpa [T,m₁,m₂,m₃,ha,hb,hc] using reduced_recovery_first_five q)
        · exact Or.inr (Or.inl (by simpa [T,m₁,m₂,m₃,ha,hb,hc] using reduced_recovery_second_five q))
        · exact Or.inr (Or.inr (by simpa [T,m₁,m₂,m₃,ha,hb,hc] using reduced_recovery_third_five q))
      rw [hS5]
      exact mul_dvd_mul (dvd_refl _) (cubic_sum_five T hside)


private theorem minimum_totalSum_permute (π : Equiv.Perm (Fin 4)) (q : Quadruple ℤ) :
    minimumTotalSum (minimumPermuteQuadruple π q) = minimumTotalSum q := by
  let x : Fin 4 → ℤ := ![q.x,q.y,q.z,q.w]
  have hs := Equiv.sum_comp π x
  simpa [x, minimumPermuteQuadruple, minimumTotalSum, Fin.sum_univ_four, add_assoc] using hs

def MinimumMultiplierAux_unitExampleInput : Parameters ℤ := ⟨1,-1,-1,1,0,1,0,1,0,0,1⟩

/-- The original ten-parameter formula reaches the base solution and its eightfold multiple. -/
theorem unit_formula_base_and_eight :
    formula MinimumMultiplierAux_unitExampleInput = ⟨3,-6,5,4⟩ ∧
    formula {MinimumMultiplierAux_unitExampleInput with u := 2, v := -2, n := -2} = ⟨24,-48,40,32⟩ := by
  exact ⟨rfl,rfl⟩

/-- The fivefold multiple is missed by the unit-multiplier formula in
every order of the four coordinates. -/
theorem unit_formula_misses_five_multiple (p : Parameters ℤ) (hk : p.k = 1)
    (π : Equiv.Perm (Fin 4)) :
    minimumPermuteQuadruple π (formula p) ≠ ⟨15,-30,25,20⟩ := by
  intro hh
  let q := formula p
  let Q := minimumPermuteQuadruple π q
  let x : Fin 4 → ℤ := ![q.x,q.y,q.z,q.w]
  let y : Fin 4 → ℤ := ![Q.x,Q.y,Q.z,Q.w]
  have hy (i : Fin 4) : y i = x (π i) := by fin_cases i <;> rfl
  have hall : ∀ i : Fin 4, (5 : ℤ) ∣ y i := by
    change ∀ i, (5 : ℤ) ∣ (![Q.x,Q.y,Q.z,Q.w] : Fin 4 → ℤ) i
    rw [show Q = ⟨15,-30,25,20⟩ from hh]
    decide
  have hdiv (i : Fin 4) : (5 : ℤ) ∣ x i := by
    have h := hall (π.symm i)
    rwa [hy,Equiv.apply_symm_apply] at h
  have hs := unit_formula_five_obstruction p hk (hdiv 0) (hdiv 1) (hdiv 2) (hdiv 3)
  rw [← minimum_totalSum_permute π (formula p),hh] at hs
  exact (by decide : ¬ (25 : ℤ) ∣ 30) hs

/-- The same exclusion stated for the ten-variable polynomial map used in
the attainment theorem. -/
theorem unit_formula_polynomials_miss_five_multiple (t : Fin 10 → ℤ)
    (π : Equiv.Perm (Fin 4)) :
    minimumPermuteQuadruple π (unitFormulaPolynomials.map (MvPolynomial.eval t)) ≠
      ⟨15,-30,25,20⟩ := by
  let p : Parameters ℤ := ⟨t 0,t 1,t 2,t 3,t 4,t 5,t 6,t 7,t 8,t 9,1⟩
  have h : (fun i => p.values i.castSucc) = t := by
    funext i
    fin_cases i <;> rfl
  rw [← h,unitFormulaPolynomials_eval]
  exact unit_formula_misses_five_multiple p rfl π

/-- Setting the eleventh input to five supplies the missed multiple. -/
theorem formula_restores_five_multiple :
    ∃ p : Parameters ℤ, p.k = 5 ∧ formula p = ⟨15,-30,25,20⟩ :=
  ⟨{MinimumMultiplierAux_unitExampleInput with k := 5},rfl,rfl⟩

end FourCubes.Minimum

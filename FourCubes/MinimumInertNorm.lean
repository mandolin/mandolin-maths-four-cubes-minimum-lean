module

public import FourCubes.MinimumArithmetic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Nat.Factors

@[expose] public section

namespace FourCubes.Minimum

private theorem inert_no_cube_root (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2)
    (x : ZMod p) (hx : x^3 = 1) : x = 1 := by
  have hx0 : x ≠ 0 := by
    intro hz
    simp [hz] at hx
  have h := ZMod.pow_card_sub_one_eq_one hx0
  have hindex : p-1 = 3*(p/3)+1 := by omega
  simpa only [hindex, pow_add, pow_mul, hx, one_pow, one_mul, pow_one] using h

/-- The Eisenstein norm is anisotropic over the residue field of a
prime congruent to 2 modulo 3. -/
theorem inert_eisenstein_norm_residue_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2)
    (a b : ZMod p) (h : a^2-a*b+b^2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · exact ⟨mul_self_eq_zero.mp (by simpa [hb, pow_two] using h), hb⟩
  · let x := -a/b
    have hx : x^2+x+1 = 0 := by
      dsimp [x]
      field_simp [hb]
      linear_combination h
    have hx3 : x^3 = 1 := by linear_combination (x-1)*hx
    have hx1 := inert_no_cube_root p hp x hx3
    have h3 : (3 : ZMod p) = 0 := by
      have hsum : (1 : ZMod p)^2+1+1 = 0 := hx1 ▸ hx
      linear_combination hsum
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h <;> omega

/-- If an inert prime divides an integral Eisenstein norm, its square
also divides the norm. -/
theorem inert_eisenstein_norm_sq_dvd {p : ℕ} (prime : p.Prime) (hp : p % 3 = 2)
    (a b : ℤ) (h : (p : ℤ) ∣ a^2-a*b+b^2) :
    (p : ℤ)^2 ∣ a^2-a*b+b^2 := by
  letI : Fact p.Prime := ⟨prime⟩
  have hz : (a : ZMod p)^2-(a : ZMod p)*(b : ZMod p)+(b : ZMod p)^2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  obtain ⟨ha,hb⟩ := inert_eisenstein_norm_residue_zero p hp _ _ hz
  obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨v,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  exact ⟨u^2-u*v+v^2, by ring⟩

/-- Clearing denominators that are units at p preserves the exclusion of
valuation one, even after multiplying by a rational normalization. -/
theorem inert_cleared_norm_sq_dvd {p : ℕ} (prime : p.Prime) (hp : p % 3 = 2)
    (a b c d z : ℤ) (hc : ¬ (p : ℤ) ∣ c) (hd : ¬ (p : ℤ) ∣ d)
    (h : d*z = c*(a^2-a*b+b^2)) (hz : (p : ℤ) ∣ z) :
    (p : ℤ)^2 ∣ z := by
  have hP := Nat.prime_iff_prime_int.mp prime
  have hn : (p : ℤ) ∣ a^2-a*b+b^2 :=
    (hP.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hz d)).resolve_left hc
  have hs := inert_eisenstein_norm_sq_dvd prime hp a b hn
  have hrel : IsRelPrime ((p : ℤ)^2) d := (hP.irreducible.isRelPrime_iff_not_dvd.mpr hd).pow_left
  exact hrel.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_of_dvd_right hs c)

/-- At a hit with unit content the pair sum has a single factor p, so its
entire p-divisibility must come from its gcd factor. -/
theorem pair_factor_dvd_of_norm {p : ℕ} (prime : p.Prime)
    (g z c x : ℤ) (hc : ¬ (p : ℤ) ∣ c) (hx : ¬ (p : ℤ) ∣ x)
    (h : g*z = c*((p : ℤ)*x))
    (hnorm : (p : ℤ) ∣ z → (p : ℤ)^2 ∣ z) : (p : ℤ) ∣ g := by
  by_contra hg
  have hP := Nat.prime_iff_prime_int.mp prime
  have hcx : ¬ (p : ℤ) ∣ c*x := fun hd => (hP.dvd_mul.mp hd).elim hc hx
  have hz : (p : ℤ) ∣ z := (hP.dvd_mul.mp
    (h.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right (p : ℤ) x) c)).resolve_left hg
  have hsq : (p : ℤ)^2 ∣ c*((p : ℤ)*x) := h ▸ dvd_mul_of_dvd_right (hnorm hz) g
  rw [pow_two, mul_left_comm c, mul_dvd_mul_iff_left hP.ne_zero] at hsq
  exact hcx hsq

/-- The cleared gcd-product identity and the three norm restrictions
contradict a hit with unit content. -/
theorem inert_unit_content_contradiction {p : ℕ} (prime : p.Prime)
    (g z c x : Fin 3 → ℤ) (d e s : ℤ)
    (hc : ∀ j, ¬ (p : ℤ) ∣ c j) (hx : ∀ j, ¬ (p : ℤ) ∣ x j)
    (he : ¬ (p : ℤ) ∣ e) (hs : ¬ (p : ℤ) ∣ s)
    (hpair : ∀ j, g j*z j = c j*((p : ℤ)*x j))
    (hnorm : ∀ j, (p : ℤ) ∣ z j → (p : ℤ)^2 ∣ z j)
    (hprod : d*(∏ j, g j) = e*((p : ℤ)*s)) : False := by
  have hP := Nat.prime_iff_prime_int.mp prime
  have hg : ∀ j, (p : ℤ) ∣ g j := fun j =>
    pair_factor_dvd_of_norm prime (g j) (z j) (c j) (x j) (hc j) (hx j) (hpair j) (hnorm j)
  have hdiv : (p : ℤ)^3 ∣ ∏ j, g j := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ => (p : ℤ)) g (fun j _ => hg j)
  have hsq : (p : ℤ)^2 ∣ e*((p : ℤ)*s) :=
    hprod ▸ dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans hdiv) d
  rw [pow_two, mul_left_comm e, mul_dvd_mul_iff_left hP.ne_zero] at hsq
  exact (hP.dvd_mul.mp hsq).elim he hs

/-- The elementary prime-existence argument for the class 2 modulo 3,
with an arbitrary size bound. -/
theorem exists_inert_prime_gt (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ bound < p := by
  let M := (bound+1).factorial
  let N := 3*M-1
  have hM : 0 < M := Nat.factorial_pos _
  have hN : N ≠ 0 := by dsimp [N]; omega
  have hmod : N % 3 = 2 := by dsimp [N]; omega
  have hfactor : ∃ p ∈ N.primeFactorsList, p % 3 = 2 := by
    by_contra hn
    have hone (p) (hp : p ∈ N.primeFactorsList) : p % 3 = 1 := by
      have hdiv := Nat.dvd_of_mem_primeFactorsList hp
      have h3 : p % 3 ≠ 0 := by
        intro h
        have H := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hdiv)
        omega
      have h2 : p % 3 ≠ 2 := fun h => hn ⟨p,hp,h⟩
      omega
    have prod_one (l : List ℕ) (hl : ∀ n ∈ l, n % 3 = 1) : l.prod % 3 = 1 := by
      induction l with
      | nil => decide
      | cons n l ih =>
        rw [List.prod_cons, Nat.mul_mod, hl n (List.mem_cons_self ..),
          ih (fun m hm => hl m (List.mem_cons_of_mem _ hm))]
    have he := prod_one _ hone
    rw [Nat.prod_primeFactorsList hN, hmod] at he
    omega
  obtain ⟨p,hp,hpmod⟩ := hfactor
  refine ⟨p, Nat.prime_of_mem_primeFactorsList hp, hpmod, ?_⟩
  by_contra hn
  have hp_dvd_M : p ∣ M :=
    Nat.dvd_factorial (Nat.prime_of_mem_primeFactorsList hp).pos (by omega)
  have hp_dvd_3M := dvd_mul_of_dvd_right hp_dvd_M 3
  have hp_dvd_N := Nat.dvd_of_mem_primeFactorsList hp
  have hp_dvd_1 : p ∣ 1 := by
    have h := Nat.dvd_sub hp_dvd_3M hp_dvd_N
    have hdiff : 3*M-N = 1 := by dsimp [N]; omega
    rwa [hdiff] at h
  exact (Nat.prime_of_mem_primeFactorsList hp).ne_one (Nat.dvd_one.mp hp_dvd_1)

/-- The prime for §5.2 can be chosen outside any finite exceptional set. -/
theorem exists_inert_prime_avoiding (bad : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ 19 < p ∧ p ∉ bad := by
  obtain ⟨p,hp,hm,hgt⟩ := exists_inert_prime_gt (max 19 (bad.sup id))
  exact ⟨p, hp, hm, (le_max_left _ _).trans_lt hgt, fun hb =>
    (lt_irrefl p) ((Finset.le_sup (f := id) hb).trans_lt ((le_max_right _ _).trans_lt hgt))⟩

end FourCubes.Minimum

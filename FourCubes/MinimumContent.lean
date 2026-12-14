module

public import FourCubes.MinimumGcdNormalization
public import FourCubes.MinimumPolynomialNorm
public import FourCubes.MinimumInertNorm
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section


namespace FourCubes.Minimum

open MvPolynomial

private theorem rational_common_divisor_of_finset_gcd {σ ι : Type*}
    [NormalizedGCDMonoid (MvPolynomial σ ℤ)] (S : Finset ι)
    (v : ι → MvPolynomial σ ℤ) (p : MvPolynomial σ ℚ)
    (hp : ∀ i ∈ S, p ∣ map (algebraMap ℤ ℚ) (v i)) :
    p ∣ map (algebraMap ℤ ℚ) (S.gcd v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      rw [Finset.gcd_insert]
      exact mvPolynomial_fraction_common_divisor _ _ _
        (hp i (Finset.mem_insert_self _ _)) (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

/-- Extract integral polynomial content and retain the cubic identity
and rational relative primitivity of the residual tuple. -/
theorem minimum_integer_polynomial_content {σ : Type*} (f : Quadruple (MvPolynomial σ ℤ))
    (hf : f.cubeSum = 0) :
    ∃ (D : MvPolynomial σ ℤ) (v : Quadruple (MvPolynomial σ ℤ)),
      f = v.scale D ∧ v.cubeSum = 0 ∧
      ∀ p : MvPolynomial σ ℚ,
        p ∣ map (algebraMap ℤ ℚ) v.x → p ∣ map (algebraMap ℤ ℚ) v.y →
        p ∣ map (algebraMap ℤ ℚ) v.z → p ∣ map (algebraMap ℤ ℚ) v.w → IsUnit p := by
  classical
  let R := MvPolynomial σ ℤ
  letI : StrongNormalizationMonoid R := UniqueFactorizationMonoid.normalizationMonoid
  letI : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let F : Fin 4 → R := ![f.x,f.y,f.z,f.w]
  let D := Finset.univ.gcd F
  obtain ⟨V,hF,hV⟩ := Finset.extract_gcd F Finset.univ_nonempty
  let v : Quadruple R := ⟨V 0,V 1,V 2,V 3⟩
  have hfac : f = v.scale D := by
    apply Quadruple.ext
    · exact hF 0 (Finset.mem_univ _)
    · exact hF 1 (Finset.mem_univ _)
    · exact hF 2 (Finset.mem_univ _)
    · exact hF 3 (Finset.mem_univ _)
  by_cases hD : D = 0
  · let u : Quadruple R := ⟨1,-1,0,0⟩
    refine ⟨0,u,?_,by simp only [u,Quadruple.cubeSum]; ring,?_⟩
    · rw [hfac,hD]
      apply Quadruple.ext <;> simp [Quadruple.scale]
    · intro p hp _ _ _
      exact isUnit_of_dvd_unit (by simpa [u] using hp) isUnit_one
  · refine ⟨D,v,hfac,?_,?_⟩
    · have he : f.cubeSum = D^3*v.cubeSum := by
        rw [hfac,Quadruple.cubeSum_scale]
      exact (mul_eq_zero.mp (he.symm.trans hf)).resolve_left (pow_ne_zero _ hD)
    · intro p hx hy hz hw
      have hp : ∀ i : Fin 4, p ∣ map (algebraMap ℤ ℚ) (V i) := by
        intro i
        fin_cases i
        exacts [hx,hy,hz,hw]
      have hd := rational_common_divisor_of_finset_gcd Finset.univ V p (fun i _ => hp i)
      rw [hV,map_one] at hd
      exact isUnit_of_dvd_unit hd isUnit_one

/-- The three pair sums that use the first coordinate. -/
def minimumLeftPairSum {R : Type*} [Add R] (v : Quadruple R) (j : Fin 3) : R :=
  v.x + (![v.y,v.z,v.w] : Fin 3 → R) j

/-- Their complementary pair sums, in the same order. -/
def minimumRightPairSum {R : Type*} [Add R] (v : Quadruple R) (j : Fin 3) : R :=
  (![v.z+v.w,v.y+v.w,v.y+v.z] : Fin 3 → R) j

def minimumTotalSum {R : Type*} [Add R] (v : Quadruple R) : R := v.x+v.y+v.z+v.w

private theorem minimum_reduced_pair_norm {σ : Type*} (x y z w : MvPolynomial σ ℚ)
    (hcube : x^3+y^3+z^3+w^3 = 0) (hleft : x+y ≠ 0) (hright : z+w ≠ 0) :
    ∃ U : MvPolynomial σ ℚ,
      x+y = rationalPairSumGcd (x+y) (x+y+z+w)*U ∧
      ∃ k : ℚ, k ≠ 0 ∧ ∃ A B : MvPolynomial σ ℚ, U = C k * (A^2-A*B+B^2) := by
  letI : GCDMonoid (MvPolynomial σ ℚ) := UniqueFactorizationMonoid.toGCDMonoid _
  let g := rationalPairSumGcd (x+y) (x+y+z+w)
  obtain ⟨a,b,hA,hS,hab⟩ := extract_gcd (x+y) (x+y+z+w)
  change x+y = g*a at hA
  change x+y+z+w = g*b at hS
  let c := a-b
  have hC : z+w = -(g*c) := by dsimp only [c]; linear_combination hS - hA
  have hg : g ≠ 0 := fun h => hleft (by rw [hA,h,zero_mul])
  have ha : a ≠ 0 := fun h => hleft (by rw [hA,h,mul_zero])
  have hc : c ≠ 0 := fun h => hright (by rw [hC,h,mul_zero,neg_zero])
  have hrel : IsRelPrime a c := by
    intro p hp hq
    exact
    (gcd_isUnit_iff_isRelPrime.mp hab) hp (by
      rw [show b = a-c from by dsimp only [c]; ring]
      exact dvd_sub hp hq)
  exact ⟨a,hA,reduced_pair_sum_rational_norm hg ha hc hrel hcube hA hC⟩

/-- Pair sums of a rationally primitive cubic tuple give the three
reduced norm quotients and the product of their gcds. -/
theorem minimum_rational_pair_norms {σ : Type*} (v : Quadruple (MvPolynomial σ ℚ))
    (hcube : v.cubeSum = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ, p ∣ v.x → p ∣ v.y → p ∣ v.z → p ∣ v.w → IsUnit p)
    (hs : minimumTotalSum v ≠ 0)
    (hL : ∀ j, minimumLeftPairSum v j ≠ 0) (hR : ∀ j, minimumRightPairSum v j ≠ 0) :
    ∃ (G U A B : Fin 3 → MvPolynomial σ ℚ) (k : Fin 3 → ℚ) (c : ℚ),
      (∀ j, k j ≠ 0) ∧ c ≠ 0 ∧
      (∀ j, minimumLeftPairSum v j = G j*U j) ∧
      (∀ j, U j = C (k j)*((A j)^2-A j*B j+(B j)^2)) ∧
      ∏ j, G j = C c * minimumTotalSum v := by
  let G (j : Fin 3) := rationalPairSumGcd (minimumLeftPairSum v j) (minimumTotalSum v)
  have hCube : v.x^3+v.y^3+v.z^3+v.w^3 = 0 := hcube
  have hnorm (j : Fin 3) : ∃ U : MvPolynomial σ ℚ,
      minimumLeftPairSum v j = G j*U ∧
      ∃ k : ℚ, k ≠ 0 ∧ ∃ A B : MvPolynomial σ ℚ, U = C k * (A^2-A*B+B^2) := by
    fin_cases j
    · exact minimum_reduced_pair_norm v.x v.y v.z v.w hCube (hL 0) (hR 0)
    · have h := minimum_reduced_pair_norm v.x v.z v.y v.w (by linear_combination hCube) (hL 1) (hR 1)
      simpa [G, minimumLeftPairSum, minimumTotalSum,
        show v.x+v.z+v.y+v.w = v.x+v.y+v.z+v.w by ring] using h
    · have h := minimum_reduced_pair_norm v.x v.w v.y v.z (by linear_combination hCube) (hL 2) (hR 2)
      simpa [G, minimumLeftPairSum, minimumTotalSum,
        show v.x+v.w+v.y+v.z = v.x+v.y+v.z+v.w by ring] using h
  choose U hU k hk A B hAB using hnorm
  obtain ⟨c,hc,hProd⟩ := rational_pair_sum_gcd_product v.x v.y v.z v.w hCube
    (fun p hp hx hy hz hw => hp.not_unit (hprim p hx hy hz hw)) hs
  refine ⟨G,U,A,B,k,c,hk,hc,hU,hAB,?_⟩
  simpa [G, Fin.prod_univ_three, minimumLeftPairSum, minimumTotalSum]
    using hProd

structure MinimumContentAux_MinimumInertCertificate {σ : Type*} (v : Quadruple (MvPolynomial σ ℤ)) where
  (g u a b : Fin 3 → MvPolynomial σ ℤ)
  (pairScale normDen normNum : Fin 3 → ℤ)
  (prodDen prodNum : ℤ)
  pairScale_ne : ∀ j, pairScale j ≠ 0
  normDen_ne : ∀ j, normDen j ≠ 0
  normNum_ne : ∀ j, normNum j ≠ 0
  prodNum_ne : prodNum ≠ 0
  pair_eq : ∀ j, g j*u j = C (pairScale j)*minimumLeftPairSum v j
  norm_eq : ∀ j, C (normDen j)*u j = C (normNum j)*((a j)^2-a j*b j+(b j)^2)
  prod_eq : C prodDen*(∏ j, g j) = C prodNum*minimumTotalSum v

private theorem rational_den_mul (q : ℚ) : (q.den : ℚ)*q = q.num := by
  rw [mul_comm]
  apply (eq_div_iff (by exact_mod_cast q.den_nz)).mp
  exact q.num_div_den.symm

private theorem minimum_integer_inert_certificate {σ : Type*} (v : Quadruple (MvPolynomial σ ℤ))
    (hcube : v.cubeSum = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ,
      p ∣ map (algebraMap ℤ ℚ) v.x → p ∣ map (algebraMap ℤ ℚ) v.y →
      p ∣ map (algebraMap ℤ ℚ) v.z → p ∣ map (algebraMap ℤ ℚ) v.w → IsUnit p)
    (hs : minimumTotalSum v ≠ 0)
    (hL : ∀ j, minimumLeftPairSum v j ≠ 0) (hR : ∀ j, minimumRightPairSum v j ≠ 0) :
    Nonempty (MinimumContentAux_MinimumInertCertificate v) := by
  let f := map (σ := σ) (algebraMap ℤ ℚ)
  let V := v.map f
  have fi : Function.Injective f := MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ))
  have hV : V.cubeSum = 0 := by rw [show V = _ from rfl,Quadruple.cubeSum_map,hcube,map_zero]
  have hVs : minimumTotalSum V = f (minimumTotalSum v) := by
    simp [V,minimumTotalSum,Quadruple.map]
  have hVL (j : Fin 3) : minimumLeftPairSum V j = f (minimumLeftPairSum v j) := by
    fin_cases j <;> simp [V,minimumLeftPairSum,Quadruple.map]
  have hVR (j : Fin 3) : minimumRightPairSum V j = f (minimumRightPairSum v j) := by
    fin_cases j <;> simp [V,minimumRightPairSum,Quadruple.map]
  obtain ⟨G,U,A,B,k,c,hk,hc,hp,hn,hprod⟩ := minimum_rational_pair_norms V hV hprim
    (by rw [hVs]; exact (map_ne_zero_iff f fi).mpr hs)
    (fun j => by rw [hVL]; exact (map_ne_zero_iff f fi).mpr (hL j))
    (fun j => by rw [hVR]; exact (map_ne_zero_iff f fi).mpr (hR j))
  choose dg hdg g hfg using fun j => mvPolynomial_clear_denominator (R := ℤ) (G j)
  choose du hdu u hfu using fun j => mvPolynomial_clear_denominator (R := ℤ) (U j)
  choose da hda a hfa using fun j => mvPolynomial_clear_denominator (R := ℤ) (A j)
  choose db hdb b hfb using fun j => mvPolynomial_clear_denominator (R := ℤ) (B j)
  let d (j : Fin 3) := da j * db j
  refine ⟨{
    g := g
    u := u
    a := fun j => C (db j)*a j
    b := fun j => C (da j)*b j
    pairScale := fun j => dg j*du j
    normDen := fun j => ((k j).den : ℤ)*(d j)^2
    normNum := fun j => du j*(k j).num
    prodDen := c.den
    prodNum := (∏ j, dg j)*c.num
    pairScale_ne := fun j => mul_ne_zero (hdg j) (hdu j)
    normDen_ne := fun j => mul_ne_zero (Int.natCast_ne_zero.mpr (k j).den_nz)
      (pow_ne_zero _ (mul_ne_zero (hda j) (hdb j)))
    normNum_ne := fun j => mul_ne_zero (hdu j) (Rat.num_ne_zero.mpr (hk j))
    prodNum_ne := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hdg j) (Rat.num_ne_zero.mpr hc)
    pair_eq := ?_
    norm_eq := ?_
    prod_eq := ?_ }⟩
  · intro j
    apply fi
    simp only [f,map_mul,map_C]
    rw [show map (algebraMap ℤ ℚ) (g j) = _ from hfg j,show map (algebraMap ℤ ℚ) (u j) = _ from hfu j,
      ← show minimumLeftPairSum V j = f (minimumLeftPairSum v j) from hVL j,hp j]
    ring
  · intro j
    apply fi
    simp only [f,map_mul,map_C,map_add,map_sub,map_pow]
    rw [show map (algebraMap ℤ ℚ) (u j) = _ from hfu j,show map (algebraMap ℤ ℚ) (a j) = _ from hfa j,
      show map (algebraMap ℤ ℚ) (b j) = _ from hfb j,hn j]
    simp only [d,map_mul]
    have hC : C ((algebraMap ℤ ℚ) ((k j).den : ℤ))*C (k j) =
        (C ((algebraMap ℤ ℚ) (k j).num) : MvPolynomial σ ℚ) := by
      rw [← C_mul]
      exact congrArg C (rational_den_mul (k j))
    linear_combination (C (du j : ℚ))*(C (da j : ℚ)*C (db j : ℚ))^2 *
      ((A j)^2-A j*B j+(B j)^2)*hC
  · apply fi
    have hG : ∏ j, f (g j) = C ((∏ j, dg j : ℤ) : ℚ)*(∏ j, G j) := by
      calc
        _ = ∏ j, C ((algebraMap ℤ ℚ) (dg j))*G j := Finset.prod_congr rfl (fun j _ => hfg j)
        _ = _ := by rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod]; rfl
    rw [map_mul,map_mul,map_prod,map_C,map_C,hG,← hVs,hprod]
    simp only [map_mul]
    have hC : C ((algebraMap ℤ ℚ) (c.den : ℤ))*C c =
        (C ((algebraMap ℤ ℚ) c.num) : MvPolynomial σ ℚ) := by
      rw [← C_mul]
      exact congrArg C (rational_den_mul c)
    linear_combination C ((∏ j, dg j : ℤ) : ℚ) * minimumTotalSum V * hC

theorem minimumLeftPairSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) (j : Fin 3) :
    minimumLeftPairSum (v.map f) j = f (minimumLeftPairSum v j) := by
  fin_cases j <;> simp [minimumLeftPairSum,Quadruple.map]

theorem minimumRightPairSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) (j : Fin 3) :
    minimumRightPairSum (v.map f) j = f (minimumRightPairSum v j) := by
  fin_cases j <;> simp [minimumRightPairSum,Quadruple.map]

theorem minimumTotalSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) : minimumTotalSum (v.map f) = f (minimumTotalSum v) := by
  simp [minimumTotalSum,Quadruple.map]

private theorem minimumLeftPairSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) (j : Fin 3) :
    minimumLeftPairSum (v.scale d) j = d*minimumLeftPairSum v j := by
  fin_cases j <;> simp [minimumLeftPairSum,Quadruple.scale,mul_add]

private theorem minimumRightPairSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) (j : Fin 3) :
    minimumRightPairSum (v.scale d) j = d*minimumRightPairSum v j := by
  fin_cases j <;> simp [minimumRightPairSum,Quadruple.scale,mul_add]

private theorem minimumTotalSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) : minimumTotalSum (v.scale d) = d*minimumTotalSum v := by
  simp [minimumTotalSum,Quadruple.scale,mul_add]

private theorem minimum_large_prime_not_dvd {p : ℕ} {a : ℤ} (h : a.natAbs < p) (ha : a ≠ 0) :
    ¬ (p : ℤ) ∣ a := fun hd => h.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hd ha)

/-- Outside a bound determined by the residual polynomial tuple, inert
primes cannot be carried by a hit of that tuple at which the selected sums
of the rescaled target are prime to p. -/
theorem minimum_residual_inert_bound {σ : Type*} (v : Quadruple (MvPolynomial σ ℤ))
    (hcube : v.cubeSum = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ,
      p ∣ map (algebraMap ℤ ℚ) v.x → p ∣ map (algebraMap ℤ ℚ) v.y →
      p ∣ map (algebraMap ℤ ℚ) v.z → p ∣ map (algebraMap ℤ ℚ) v.w → IsUnit p) :
    ∃ bound : ℕ, ∀ p : ℕ, p.Prime → p % 3 = 2 → bound < p →
      ∀ (t : σ → ℤ) (q : Quadruple ℤ),
        (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j) →
        (∀ j, minimumRightPairSum q j ≠ 0) →
        ¬ (p : ℤ) ∣ minimumTotalSum q → v.map (eval t) ≠ q.scale (p : ℤ) := by
  classical
  by_cases hgood : minimumTotalSum v ≠ 0 ∧
    (∀ j, minimumLeftPairSum v j ≠ 0) ∧ (∀ j, minimumRightPairSum v j ≠ 0)
  · obtain ⟨E⟩ := minimum_integer_inert_certificate v hcube hprim hgood.1 hgood.2.1 hgood.2.2
    let bnd (j : Fin 3) := max (E.pairScale j).natAbs (max (E.normDen j).natAbs (E.normNum j).natAbs)
    let bound := max E.prodNum.natAbs (Finset.univ.sup bnd)
    refine ⟨bound,fun p hp hm hbound t q hqL hqR hqS hhit => ?_⟩
    have hb (j : Fin 3) : bnd j < p :=
      ((Finset.le_sup (s := Finset.univ) (f := bnd) (Finset.mem_univ j)).trans (le_max_right _ _)).trans_lt hbound
    have hpC (j : Fin 3) : ¬ (p : ℤ) ∣ E.pairScale j :=
      minimum_large_prime_not_dvd ((le_max_left _ _).trans_lt (hb j)) (E.pairScale_ne j)
    have hpD (j : Fin 3) : ¬ (p : ℤ) ∣ E.normDen j :=
      minimum_large_prime_not_dvd (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hb j)) (E.normDen_ne j)
    have hpN (j : Fin 3) : ¬ (p : ℤ) ∣ E.normNum j :=
      minimum_large_prime_not_dvd (((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hb j)) (E.normNum_ne j)
    have hn : ¬ (p : ℤ) ∣ E.prodNum :=
      minimum_large_prime_not_dvd ((le_max_left _ _).trans_lt hbound) E.prodNum_ne
    refine inert_unit_content_contradiction hp (fun j => (E.g j).eval t)
      (fun j => (E.u j).eval t) E.pairScale (minimumLeftPairSum q)
      E.prodDen E.prodNum (minimumTotalSum q) hpC hqL hn hqS ?_ ?_ ?_
    · intro j
      have h := congrArg (eval t) (E.pair_eq j)
      simpa only [map_mul,eval_C,← minimumLeftPairSum_map,hhit,minimumLeftPairSum_scale] using h
    · intro j
      apply inert_cleared_norm_sq_dvd hp hm ((E.a j).eval t) ((E.b j).eval t) _ _ _ (hpN j) (hpD j)
      simpa only [map_mul,eval_C,map_add,map_sub,map_pow] using congrArg (eval t) (E.norm_eq j)
    · simpa only [map_mul,map_prod,eval_C,← minimumTotalSum_map,hhit,minimumTotalSum_scale] using
        congrArg (eval t) E.prod_eq
  · refine ⟨0,fun p hp _ _ t q hqL hqR hqS hhit => hgood ⟨?_,?_,?_⟩⟩
    · intro h
      have H := congrArg (eval t) h
      rw [← minimumTotalSum_map,hhit,minimumTotalSum_scale,map_zero] at H
      exact hqS ((mul_eq_zero.mp H).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero) ▸ dvd_zero _)
    · intro j h
      have H := congrArg (eval t) h
      rw [← minimumLeftPairSum_map,hhit,minimumLeftPairSum_scale,map_zero] at H
      exact hqL j ((mul_eq_zero.mp H).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero) ▸ dvd_zero _)
    · intro j h
      have H := congrArg (eval t) h
      rw [← minimumRightPairSum_map,hhit,minimumRightPairSum_scale,map_zero] at H
      exact hqR j ((mul_eq_zero.mp H).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero))

/-- An admissible prime-scaled primitive hit forces the content to be
`p` up to sign and the residual tuple to be the primitive target up to
the same sign. The content polynomial is nonconstant. -/
theorem minimum_inert_content_hit {σ : Type*} (f v : Quadruple (MvPolynomial σ ℤ))
    (D : MvPolynomial σ ℤ) (hfac : f = v.scale D)
    {p : ℕ} (hp : p.Prime) (hD : (D.coeff 0).natAbs < p)
    (t : σ → ℤ) (q : Quadruple ℤ)
    (hresidual : ∀ Q : Quadruple ℤ, (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum Q j) →
      (∀ j, minimumRightPairSum Q j ≠ 0) → ¬ (p : ℤ) ∣ minimumTotalSum Q →
      v.map (eval t) ≠ Q.scale (p : ℤ))
    (hqL : ∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j)
    (hqR : ∀ j, minimumRightPairSum q j ≠ 0)
    (hqS : ¬ (p : ℤ) ∣ minimumTotalSum q)
    (hbez : ∃ a b c d : ℤ, a*q.x+b*q.y+c*q.z+d*q.w = 1)
    (hhit : f.map (eval t) = q.scale (p : ℤ)) :
    (∀ c : ℤ, D ≠ C c) ∧
      ((D.eval t = (p : ℤ) ∧ v.map (eval t) = q) ∨
      (D.eval t = -(p : ℤ) ∧ v.map (eval t) = q.scale (-1))) := by
  classical
  let d := D.eval t
  let V := v.map (eval t)
  have he : V.scale d = q.scale (p : ℤ) := by
    rw [← hhit,hfac]
    simp [d,V,Quadruple.map,Quadruple.scale]
  have hx : d ∣ (p : ℤ)*q.x := ⟨V.x,(congrArg Quadruple.x he).symm⟩
  have hy : d ∣ (p : ℤ)*q.y := ⟨V.y,(congrArg Quadruple.y he).symm⟩
  have hz : d ∣ (p : ℤ)*q.z := ⟨V.z,(congrArg Quadruple.z he).symm⟩
  have hw : d ∣ (p : ℤ)*q.w := ⟨V.w,(congrArg Quadruple.w he).symm⟩
  have hd : d ∣ (p : ℤ) := by
    obtain ⟨a,b,c,e,h⟩ := hbez
    have hs := Int.dvd_add (Int.dvd_add (Int.dvd_add (dvd_mul_of_dvd_right hx a)
      (dvd_mul_of_dvd_right hy b)) (dvd_mul_of_dvd_right hz c)) (dvd_mul_of_dvd_right hw e)
    have heq : (p : ℤ) = a*((p : ℤ)*q.x)+b*((p : ℤ)*q.y)+c*((p : ℤ)*q.z)+e*((p : ℤ)*q.w) := by
      linear_combination -(p : ℤ)*h
    rwa [heq]
  have hdabs : d.natAbs = p := by
    rcases (Nat.dvd_prime hp).mp (Int.dvd_natCast.mp hd) with hd1 | hdp
    · have hU := Int.isUnit_iff_natAbs_eq.mpr hd1
      have hd2 : d*d = 1 := by
        rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> decide
      have hsign : V = (q.scale d).scale (p : ℤ) := by
        have hs := congrArg (fun w : Quadruple ℤ => w.scale d) he
        simpa only [Quadruple.scale_scale,hd2,show V.scale 1 = V by
          apply Quadruple.ext <;> simp [Quadruple.scale],mul_comm d (p : ℤ)] using hs
      have hP := Nat.prime_iff_prime_int.mp hp
      have hUd : ¬ (p : ℤ) ∣ d := fun h => hP.not_unit (isUnit_of_dvd_unit h hU)
      have hL j : ¬ (p : ℤ) ∣ minimumLeftPairSum (q.scale d) j := by
        rw [minimumLeftPairSum_scale]
        exact fun h => hqL j ((hP.dvd_mul.mp h).resolve_left hUd)
      have hR j : minimumRightPairSum (q.scale d) j ≠ 0 := by
        rw [minimumRightPairSum_scale]
        exact mul_ne_zero hU.ne_zero (hqR j)
      have hS : ¬ (p : ℤ) ∣ minimumTotalSum (q.scale d) := by
        rw [minimumTotalSum_scale]
        exact fun h => hqS ((hP.dvd_mul.mp h).resolve_left hUd)
      exact (hresidual _ hL hR hS hsign).elim
    · exact hdp
  refine ⟨fun c hc => ?_,?_⟩
  · have hval : d = c := by
      change D.eval t = c
      rw [hc,eval_C]
    have hcoeff : D.coeff 0 = c := by rw [hc,coeff_C]; simp
    exact hD.ne (hcoeff.symm ▸ hval ▸ hdabs)
  · have hp₀ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    rcases Int.natAbs_eq_natAbs_iff.mp (show d.natAbs = (p : ℤ).natAbs by simpa using hdabs) with h | h
    · exact Or.inl ⟨h,Quadruple.scale_injective hp₀ (by simpa only [h] using he)⟩
    · refine Or.inr ⟨h,Quadruple.scale_injective hp₀ ?_⟩
      rw [Quadruple.scale_scale,mul_neg_one]
      have hs := congrArg (fun w : Quadruple ℤ => w.scale (-1)) he
      simpa only [Quadruple.scale_scale,h,neg_one_mul,neg_neg] using hs

end FourCubes.Minimum

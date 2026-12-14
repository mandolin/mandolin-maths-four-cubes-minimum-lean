module

public import FourCubes.MinimumBranchComponents
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

namespace FourCubes.Minimum

attribute [local instance 2000] OreLocalization.instAlgebra

open MvPolynomial

/-- An algebraic equation with nonzero constant coefficient yields a
nonzero base-ring element divisible by the source element. -/
private theorem exists_base_multiple_of_source {T R : Type*}
    [CommRing T] [IsDomain T] [CommRing R] [IsDomain R]
    (g : T →+* R) (f : FractionRing T →+* FractionRing R)
    (hf : ∀ t, f (algebraMap T (FractionRing T) t) = algebraMap R (FractionRing R) (g t))
    (x : R) (p : Polynomial (FractionRing T)) (hp₀ : p.coeff 0 ≠ 0)
    (hp : p.eval₂ f (algebraMap R (FractionRing R) x) = 0) :
    ∃ t : T, t ≠ 0 ∧ ∃ r : R, g t = x*r := by
  let Q := IsLocalization.integerNormalization (nonZeroDivisors T) p
  let i := algebraMap T (FractionRing T)
  let j := algebraMap R (FractionRing R)
  obtain ⟨c,hc,hQ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors T) p
  have hc₀ : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hci : i c ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective T _)).mpr hc₀
  change Q.map i = c • p at hQ
  rw [← algebraMap_smul (FractionRing T) c p, Polynomial.smul_eq_C_mul] at hQ
  have hcoeff : Q.coeff 0 ≠ 0 := by
    have h := congrArg (fun q : Polynomial (FractionRing T) => q.coeff 0) hQ
    simp only [Polynomial.coeff_map,Polynomial.coeff_C_mul] at h
    intro hz
    rw [hz,map_zero] at h
    exact mul_ne_zero hci hp₀ h.symm
  have hvanish : Q.eval₂ g x = 0 := by
    apply IsFractionRing.injective R (FractionRing R)
    have h := congrArg (Polynomial.eval₂RingHom f (j x)) hQ
    change (Q.map i).eval₂ f (j x) = (Polynomial.C (i c) * p).eval₂ f (j x) at h
    have he : f.comp i = j.comp g := RingHom.ext hf
    rw [Polynomial.eval₂_map,he,← Polynomial.eval₂_map g j (j x),
      Polynomial.eval₂_at_apply,← Polynomial.eval₂_eq_eval_map,
      Polynomial.eval₂_mul, hp,mul_zero] at h
    exact h.trans (map_zero j).symm
  obtain ⟨q,hq⟩ := (Polynomial.X_dvd_sub_C (p := Q))
  have h := congrArg (Polynomial.eval₂RingHom g x) hq
  change (Q - Polynomial.C (Q.coeff 0)).eval₂ g x = (Polynomial.X * q).eval₂ g x at h
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_C,Polynomial.eval₂_mul,Polynomial.eval₂_X,
    hvanish,zero_sub] at h
  refine ⟨Q.coeff 0,hcoeff,-(q.eval₂ g x),?_⟩
  rw [mul_neg,← h,neg_neg]

set_option maxHeartbeats 800000 in
/-- A nonzero denominator in a dominant component is nonzero at every
component point lying over a specified nonempty principal open of
the target. -/
theorem minimum_dominant_branch_denominator_open {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0))
    (d : MvPolynomial (Fin n) ℚ) (hd : d ∉ P) :
    ∃ D : MinimumTableAmbientRing, D ∉ minimumTableIdeal ∧
      ∀ t : Fin n → ℚ, P ≤ RingHom.ker (eval t) →
        (aeval a D).eval t ≠ 0 → d.eval t ≠ 0 := by
  let R := MinimumBranchCoordinateRing P
  let F := FractionRing R
  let i := algebraMap R F
  let S := ↥minimumRationalTableField
  let emb := minimumDominantBranchEmbedding a P hdom
  let e := minimumTableCoordinateFunctionField
  letI := emb.toRingHom.toAlgebra
  letI : FiniteDimensional S F := minimum_dominant_branch_embedding_finite a P hdom hsize
  let q := Ideal.Quotient.mk P
  let g : MinimumTableCoordinateRing →+* R :=
    (Ideal.quotientMapₐ P (aeval a) hdom.ge).toRingHom
  let f := emb.toRingHom.comp e.toRingHom
  have hf (t : MinimumTableCoordinateRing) :
      f (algebraMap _ (FractionRing MinimumTableCoordinateRing) t) = i (g t) := by
    obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact minimum_dominant_branch_embedding_mk a P hdom Q
  let x := i (q d)
  have hx : x ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective R F)).mpr
    (fun h => hd (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let p := (minpoly S x).map e.symm.toRingHom
  have hInt : IsIntegral S x := IsIntegral.of_finite S x
  have hp₀ : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact (map_ne_zero_iff _ e.symm.injective).mpr (minpoly.coeff_zero_ne_zero hInt hx)
  have hcomp : f.comp e.symm.toRingHom = emb.toRingHom := by
    apply RingHom.ext
    intro s
    change emb (e (e.symm s)) = emb s
    rw [e.apply_symm_apply]
  have hp : p.eval₂ f x = 0 := by
    rw [Polynomial.eval₂_map,hcomp]
    exact minpoly.aeval S x
  obtain ⟨D,hD,v,hv⟩ := exists_base_multiple_of_source g f hf (q d) p hp₀ hp
  obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective D
  obtain ⟨V,rfl⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨Q,fun h => hD (Ideal.Quotient.eq_zero_iff_mem.mpr h),fun t ht hQt hdt => ?_⟩
  have hbranch : aeval a Q - d*V ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (aeval a Q - d*V) = 0
    rw [map_sub,map_mul]
    exact sub_eq_zero.mpr hv
  have h := ht hbranch
  change (aeval a Q - d*V).eval t = 0 at h
  rw [map_sub,map_mul,hdt,zero_mul,sub_zero] at h
  exact hQt h

/-- An equality at a fraction in the function field specializes at
any point at which that fraction's denominator is nonzero. -/
private theorem specialize_root_of_fraction {R K : Type*}
    [CommRing R] [IsDomain R] [Field K] (f : R →+* K) (p : Polynomial R) (u v : R)
    (hv : f v ≠ 0)
    (h : p.eval₂ (algebraMap R (FractionRing R))
      (algebraMap R (FractionRing R) u / algebraMap R (FractionRing R) v) = 0) :
    (p.map f).eval (f u / f v) = 0 := by
  let i := algebraMap R (FractionRing R)
  have hv₀ : v ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun hz => hv (by rw [hz,map_zero]))
  have hscale := Polynomial.scaleRoots_eval₂_eq_zero_of_eval₂_div_eq_zero
    (IsFractionRing.injective R (FractionRing R)) h hv₀
  have hR : (p.scaleRoots v).eval u = 0 := by
    apply IsFractionRing.injective R (FractionRing R)
    rwa [← Polynomial.eval₂_at_apply i u,map_zero]
  have hK : (p.scaleRoots v).eval₂ f (f u) = 0 := by
    rw [Polynomial.eval₂_at_apply,hR,map_zero]
  have hval : f v * (f u / f v) = f u := by
    rw [mul_comm,div_mul_cancel₀ _ hv]
  rw [← hval,Polynomial.scaleRoots_eval₂_mul] at hK
  rw [← Polynomial.eval₂_eq_eval_map]
  exact (mul_eq_zero.mp hK).resolve_left (pow_ne_zero _ hv)

noncomputable def MinimumBranchDenominatorAux_tableCoordinatePullback : MinimumTableCoordinateRing →ₐ[ℚ] MinimumOrdinaryPolynomial :=
  Ideal.Quotient.liftₐ minimumTableIdeal minimumTablePolynomialMap fun Q hQ => by
    apply IsFractionRing.injective MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
    change algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
      (minimumTablePolynomialMap Q) = 0 at hQ
    exact hQ.trans (map_zero _).symm

set_option maxHeartbeats 1000000 in
/-- Every rational hit on a high-degree dominant component gives a
rational root of a single polynomial in the ordinary test variables,
outside a proper closed exceptional set. The polynomial is irreducible
of degree greater than one over the ordinary test function field. -/
theorem minimum_high_degree_branch_test_obstruction {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ)
    (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal)
    (hsize : n ≤ 9 ∨ (n ≤ 10 ∧ ∃ Q ∈ P, Q ≠ 0))
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      1 < Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P))) :
    ∃ (Q : Polynomial MinimumOrdinaryPolynomial) (D : MinimumOrdinaryPolynomial),
      Irreducible (Q.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)) ∧
      1 < Q.natDegree ∧ D ≠ 0 ∧
      ∀ (t : Fin n → ℚ) (s : TestVariable → ℤ), P ≤ RingHom.ker (eval t) →
        (∀ i : Fin 11 × Bool, (a i).eval t =
          (minimumTestRationalTable i.1 i.2).eval (fun j => (s j : ℚ))) →
        D.eval (fun j => (s j : ℚ)) ≠ 0 →
        ∃ z : ℚ, (Q.map (eval (fun j => (s j : ℚ)))).eval z = 0 := by
  obtain ⟨α,p,_,hpdeg,hα,hpi,hpd⟩ := minimum_high_degree_branch_polynomial a P hdom hsize hdegree
  let T := MinimumTableCoordinateRing
  let F := MinimumOrdinaryFunctionField
  let R := MinimumBranchCoordinateRing P
  let q := Ideal.Quotient.mk P
  let i := algebraMap R (FractionRing R)
  let sInc := algebraMap minimumRationalTableField F
  let f := algebraMap MinimumOrdinaryPolynomial F
  let cT := algebraMap T (FractionRing T)
  let e := minimumTableCoordinateFunctionField
  let emb := (minimumDominantBranchEmbedding a P hdom).toRingHom
  let g : MinimumTableCoordinateRing →+* R :=
    (Ideal.quotientMapₐ P (aeval a) hdom.ge).toRingHom
  let b := MinimumBranchDenominatorAux_tableCoordinatePullback.toRingHom
  let p₀ := p.map e.symm.toRingHom
  let N := IsLocalization.integerNormalization (nonZeroDivisors T) p₀
  obtain ⟨d,hd,hN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors T) p₀
  change N.map cT = d • p₀ at hN
  rw [← algebraMap_smul (FractionRing T) d p₀,Polynomial.smul_eq_C_mul] at hN
  let Q := N.map b
  have hs (k : T) : f (b k) = sInc (e (cT k)) := by
    obtain ⟨G,rfl⟩ := Ideal.Quotient.mk_surjective k
    exact (minimum_table_coordinate_function_field_mk G).symm
  have hb (k : T) : i (g k) = emb (e (cT k)) := by
    obtain ⟨G,rfl⟩ := Ideal.Quotient.mk_surjective k
    exact (minimum_dominant_branch_embedding_mk a P hdom G).symm
  have hfmap : f.comp b = (sInc.comp e.toRingHom).comp cT := RingHom.ext hs
  have hgmap : i.comp g = (emb.comp e.toRingHom).comp cT := RingHom.ext hb
  have hinv : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
    RingHom.ext e.apply_symm_apply
  have hQmap : Q.map f = Polynomial.C (f (b d))*p.map sInc := by
    change (N.map b).map f = _
    rw [Polynomial.map_map,hfmap,← Polynomial.map_map,hN,Polynomial.map_mul,Polynomial.map_C]
    change Polynomial.C (sInc (e (cT d))) *
      (p.map e.symm.toRingHom).map (sInc.comp e.toRingHom) = _
    rw [← hs,Polynomial.map_map,RingHom.comp_assoc,hinv,RingHom.comp_id]
  have hd' : f (b d) ≠ 0 := by
    rw [hs]
    exact (map_ne_zero_iff (sInc.comp e.toRingHom) (sInc.injective.comp e.injective)).mpr
      ((map_ne_zero_iff cT (IsFractionRing.injective T _)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hd))
  have hQirr : Irreducible (Q.map f) := by
    rwa [hQmap,irreducible_isUnit_mul (hd'.isUnit.map Polynomial.C)]
  have hQdeg : Q.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective MinimumOrdinaryPolynomial F) Q,
      hQmap,Polynomial.natDegree_C_mul hd']
    exact hpd
  have hroot : (N.map g).eval₂ i α = 0 := by
    rw [Polynomial.eval₂_map,hgmap,← Polynomial.eval₂_map,hN,Polynomial.eval₂_mul,
      show p₀ = p.map e.symm.toRingHom from rfl,Polynomial.eval₂_map,RingHom.comp_assoc,hinv,
      RingHom.comp_id,hα,mul_zero]
  obtain ⟨u,v,hv,huv⟩ := IsFractionRing.div_surjective R α
  obtain ⟨A,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨V,rfl⟩ := Ideal.Quotient.mk_surjective v
  have hvnot : V ∉ P := fun h =>
    (mem_nonZeroDivisors_iff_ne_zero.mp hv) (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  obtain ⟨G,hG,hopen⟩ := minimum_dominant_branch_denominator_open a P hdom hsize V hvnot
  let D := minimumTablePolynomialMap G
  have hD : D ≠ 0 := by
    intro h
    apply hG
    apply (mem_minimum_table_ideal_iff G).mpr
    intro s
    rw [← minimum_table_polynomial_eval,show minimumTablePolynomialMap G = 0 from h,map_zero]
  refine ⟨Q,D,hQirr,hQdeg.symm ▸ hpdeg,hD,fun t s ht hhit hs => ?_⟩
  let sq := fun j => (s j : ℚ)
  let r := Ideal.Quotient.lift P (eval t) (fun _ h => ht h)
  have hvalue (H : MinimumTableAmbientRing) :
      (aeval a H).eval t = (minimumTablePolynomialMap H).eval sq := by
    rw [eval_table_map,minimum_table_polynomial_eval,
      show (fun j => (a j).eval t) = _ from funext hhit]
  have hvval : r (q V) ≠ 0 := hopen t ht (by rwa [hvalue G])
  have hmap : (eval sq).comp b = r.comp g := by
    apply RingHom.ext
    intro x
    obtain ⟨H,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hvalue H).symm
  refine ⟨r (q A)/r (q V),?_⟩
  change ((N.map b).map (eval sq)).eval _ = 0
  rw [Polynomial.map_map,hmap,← Polynomial.map_map]
  rw [← huv] at hroot
  exact specialize_root_of_fraction r (N.map g) (q A) (q V) hvval hroot

end FourCubes.Minimum

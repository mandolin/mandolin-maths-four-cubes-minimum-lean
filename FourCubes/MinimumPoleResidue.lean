module

public import FourCubes.MinimumPoleGenerator
public import FourCubes.MinimumInverse
public import FourCubes.MinimumGcdNormalization
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Algebra.MvPolynomial.Degrees

@[expose] public section


namespace FourCubes.Minimum

open Polynomial

private theorem int_polynomial_representation {K : Type*} [Field K] [Algebra ℚ K]
    (α : K) (p : ℚ[X]) :
    ∃ (d : ℤ) (P : ℤ[X]), d ≠ 0 ∧ aeval α P = (d : K) * aeval α p := by
  let M := nonZeroDivisors ℤ
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec M p
  refine ⟨d, IsLocalization.integerNormalization M p, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  change (IsLocalization.integerNormalization M p).map (algebraMap ℤ ℚ) = (d : ℤ) • p at he
  have hh := congrArg (aeval α : ℚ[X] →ₐ[ℚ] K) he
  have hmap (P : ℤ[X]) : aeval α (P.map (algebraMap ℤ ℚ)) = aeval α P := by
    rw [aeval_def, aeval_def, eval₂_map, IsScalarTower.algebraMap_eq ℤ ℚ K]
  rw [hmap, map_zsmul, zsmul_eq_mul] at hh
  exact hh

private theorem integral_primitive_element {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] :
    ∃ α : K, IsIntegral ℤ α ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element ℚ K
  have hβint : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  let g := minpoly ℚ β
  let M := nonZeroDivisors ℤ
  let P := IsLocalization.integerNormalization M g
  obtain ⟨d, hd, hmap⟩ := IsLocalization.integerNormalization_spec M g
  change P.map (algebraMap ℤ ℚ) = (d : ℤ) • g at hmap
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hPne : P ≠ 0 := by
    intro hp
    have hprod : (d : ℤ) • g = 0 := by rw [← hmap, hp, Polynomial.map_zero]
    exact (smul_ne_zero hd0 (minpoly.ne_zero hβint)) hprod
  have hzero : aeval β P = 0 := by
    have h := congrArg (aeval β : ℚ[X] →ₐ[ℚ] K) hmap
    have he : aeval β (P.map (algebraMap ℤ ℚ)) = aeval β P := by
      rw [aeval_def, aeval_def, eval₂_map, IsScalarTower.algebraMap_eq ℤ ℚ K]
    rw [he, map_zsmul, show aeval β g = 0 from minpoly.aeval ℚ β, smul_zero] at h
    exact h
  let α : K := (P.leadingCoeff : K) * β
  refine ⟨α, ?_, ?_⟩
  · simpa [α, zsmul_eq_mul] using isIntegral_leadingCoeff_smul P β hzero
  · let L := IntermediateField.adjoin ℚ ({α} : Set K)
    have hα : α ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    let c : ℚ := P.leadingCoeff
    have hc0 : c ≠ 0 := by
      exact Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hPne)
    have hc : algebraMap ℚ K c ∈ L := L.algebraMap_mem c
    have hcne : algebraMap ℚ K c ≠ 0 := (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hc0
    have he : α / algebraMap ℚ K c = β := by
      apply (div_eq_iff hcne).mpr
      simp [α, c, mul_comm]
    have hmem : β ∈ L := he ▸ L.div_mem hα hc
    have hle := (IntermediateField.adjoin_le_iff (F := ℚ)).mpr (Set.singleton_subset_iff.mpr hmem)
    exact le_antisymm le_top (hβ ▸ hle)

/-- Substitute univariate numerators for the variables, multiplying
by the common denominator to the total degree of the polynomial. -/
noncomputable def MinimumPoleResidueAux_clearedSubstitution {σ : Type*} (d : ℤ)
    (A : σ → ℤ[X]) (P : MvPolynomial σ ℤ) : ℤ[X] :=
  ∑ m ∈ P.support, C (P.coeff m) * (∏ i ∈ m.support, A i ^ m i) *
    C d ^ (P.totalDegree - m.sum (fun _ e => e))

private theorem map_clearedSubstitution {σ K : Type*} [CommRing K]
    (f : ℤ[X] →+* K) (d : ℤ) (A : σ → ℤ[X]) (x : σ → K)
    (hx : ∀ i, f (A i) = f (C d) * x i) (P : MvPolynomial σ ℤ) :
    f (MinimumPoleResidueAux_clearedSubstitution d A P) =
      f (C d) ^ P.totalDegree * P.eval₂ (f.comp C) x := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
  simp only [MinimumPoleResidueAux_clearedSubstitution, map_sum, map_mul, map_prod, map_pow, RingHom.comp_apply, hx]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd := MvPolynomial.le_totalDegree hm
  change f (C (P.coeff m)) * (f (C d) ^ m.sum (fun _ e => e) *
    ∏ i ∈ m.support, x i ^ m i) * f (C d) ^ (P.totalDegree - m.sum (fun _ e => e)) = _
  have hpow : f (C d) ^ m.sum (fun _ e => e) *
      f (C d) ^ (P.totalDegree - m.sum (fun _ e => e)) = f (C d) ^ P.totalDegree := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  linear_combination (f (C (P.coeff m)) * ∏ i ∈ m.support, x i ^ m i) * hpow

private theorem rational_representation_of_primitive {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (α : K) (hα : IntermediateField.adjoin ℚ {α} = ⊤) (x : K) :
    ∃ P : ℚ[X], aeval α P = x := by
  have hx : x ∈ IntermediateField.adjoin ℚ ({α} : Set K) := by rw [hα]; exact trivial
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_toSubalgebra,
    Algebra.adjoin_singleton_eq_range_aeval] at hx
  exact hx

private theorem integral_coordinate_numerators {σ K : Type*} [Fintype σ] [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (α : K) (hα : IntermediateField.adjoin ℚ {α} = ⊤) (x : σ → K) :
    ∃ (d : ℤ) (A : σ → ℤ[X]), d ≠ 0 ∧ ∀ i, aeval α (A i) = (d : K) * x i := by
  classical
  choose P hP using fun i => rational_representation_of_primitive α hα (x i)
  choose c N hc hN using fun i => int_polynomial_representation α (P i)
  let d := ∏ i, c i
  let A (i : σ) := C (∏ j ∈ Finset.univ.erase i, c j) * N i
  refine ⟨d,A,Finset.prod_ne_zero_iff.mpr (fun i _ => hc i), fun i => ?_⟩
  simp only [A, map_mul, aeval_C, algebraMap_int_eq, hN, hP, ← mul_assoc]
  change ((↑(∏ j ∈ Finset.univ.erase i, c j) : K) * ↑(c i))*x i = (d : K)*x i
  rw [← Int.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

/-- An algebraic zero of an integral denominator, with two prescribed
nonzero evaluations, yields the same conditions modulo a fresh prime. -/
theorem integral_pole_residue_of_finite_extension {σ K : Type*} [Fintype σ] [Field K]
    [Algebra ℚ K] [FiniteDimensional ℚ K]
    (den num target : MvPolynomial σ ℤ) (x : σ → K) (m : ℤ) (hm : m ≠ 0)
    (hd : MvPolynomial.aeval x den = 0) (hn : MvPolynomial.aeval x num ≠ 0)
    (ht : MvPolynomial.aeval x target ≠ 0) :
    ∃ (p : ℕ) (r : σ → ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ m ∧
      (p : ℤ) ∣ den.eval r ∧ ¬ (p : ℤ) ∣ num.eval r ∧ ¬ (p : ℤ) ∣ target.eval r := by
  letI : CharZero K := Algebra.charZero_of_charZero ℚ K
  obtain ⟨α,hα,hprim⟩ := integral_primitive_element (K := K)
  obtain ⟨d,A,hd0,hA⟩ := integral_coordinate_numerators α hprim x
  let Q := MinimumPoleResidueAux_clearedSubstitution d A
  have hval (P : MvPolynomial σ ℤ) :
      aeval α (Q P) = (d : K) ^ P.totalDegree * MvPolynomial.aeval x P := by
    have he (z : ℤ) : aeval α (C z) = (z : K) := by simp
    have hf : ((aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom).comp C = Int.castRingHom K := by
      apply RingHom.ext
      exact he
    let f := (aeval α : ℤ[X] →ₐ[ℤ] K).toRingHom
    have hfd : f (C d) = (d : K) := he d
    have hfe := map_clearedSubstitution f d A x (fun i => hfd.symm ▸ hA i) P
    rw [show f.comp C = Int.castRingHom K from hf, hfd] at hfe
    simpa only [f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def,
      algebraMap_int_eq] using hfe
  have hfne (P : MvPolynomial σ ℤ) (hp : MvPolynomial.aeval x P ≠ 0) : aeval α (Q P) ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr hd0)) hp
  have rep (P : MvPolynomial σ ℤ) (hp : MvPolynomial.aeval x P ≠ 0) :
      ∃ (I : ℤ[X]) (c : ℤ), c ≠ 0 ∧ aeval α (Q P) * aeval α I = (c : K) := by
    obtain ⟨u,hu⟩ := rational_representation_of_primitive α hprim (aeval α (Q P))⁻¹
    exact scaled_inverse_of_rational_representation α _ u (by rw [hu, mul_inv_cancel₀ (hfne P hp)])
  obtain ⟨I,c,hc,hI⟩ := rep num hn
  obtain ⟨J,e,he,hJ⟩ := rep target ht
  let M := m*d*c*e
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hm hd0) hc) he
  have hcM : c ∣ M := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have heM : e ∣ M := dvd_mul_left _ _
  obtain ⟨s,p,hp,havoid,hden,hnum,htarget⟩ := pole_residue_of_integral_generator α hα
    (Q den) (Q num) (Q target) I J M c e hM hcM heM (by rw [hval, hd, mul_zero]) hI hJ
  letI : Fact p.Prime := ⟨hp⟩
  let f : ℤ[X] →+* ZMod p := (Int.castRingHom (ZMod p)).comp (evalRingHom s)
  have hf (z : ℤ[X]) : f z = (↑(z.eval s) : ZMod p) := rfl
  have hpd : ¬ (p : ℤ) ∣ d := fun h => havoid (dvd_trans h
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _))
  have hdne : f (C d) ≠ 0 := by
    rw [hf, eval_C]
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hpd
  let r (i : σ) : ℤ := ((f (A i)) / f (C d)).val
  have hr (i : σ) : (r i : ZMod p) = (f (A i)) / f (C d) := by
    simp only [r, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hreduce (P : MvPolynomial σ ℤ) :
      (p : ℤ) ∣ (Q P).eval s ↔ (p : ℤ) ∣ P.eval r := by
    have evalQ := map_clearedSubstitution f d A (fun i => (r i : ZMod p)) (fun i => by
      change f (A i) = f (C d) * (r i : ZMod p)
      rw [hr, mul_comm (f (C d)), div_mul_cancel₀ _ hdne]) P
    have hmod : f.comp C = Int.castRingHom (ZMod p) := by
      apply RingHom.ext
      intro a
      rw [RingHom.comp_apply, hf, eval_C]
      rfl
    have hrEval : P.eval₂ (Int.castRingHom (ZMod p)) (fun i => (r i : ZMod p)) =
        (P.eval r : ZMod p) := by
      exact (MvPolynomial.eval₂_comp (Int.castRingHom (ZMod p)) r P).symm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← hf, evalQ, hmod, hrEval, mul_eq_zero, or_iff_right (pow_ne_zero _ hdne)]
  exact ⟨p,r,hp,fun h => havoid (dvd_trans h (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)),
    (hreduce den).mp hden, mt (hreduce num).mpr hnum, mt (hreduce target).mpr htarget⟩

/-- Only the finitely many coordinates of the algebraic point need to
belong to a finite extension. -/
theorem integral_pole_residue_of_algebraic_extension {σ K : Type*} [Fintype σ] [Field K]
    [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (den num target : MvPolynomial σ ℤ) (x : σ → K) (m : ℤ) (hm : m ≠ 0)
    (hd : MvPolynomial.aeval x den = 0) (hn : MvPolynomial.aeval x num ≠ 0)
    (ht : MvPolynomial.aeval x target ≠ 0) :
    ∃ (p : ℕ) (r : σ → ℤ), p.Prime ∧ ¬ (p : ℤ) ∣ m ∧
      (p : ℤ) ∣ den.eval r ∧ ¬ (p : ℤ) ∣ num.eval r ∧ ¬ (p : ℤ) ∣ target.eval r := by
  let L := IntermediateField.adjoin ℚ (Set.range x)
  letI : Finite (Set.range x) := Set.finite_range x
  letI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)
  let y (i : σ) : L := ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have hchange (P : MvPolynomial σ ℤ) : ((MvPolynomial.aeval y P : L) : K) = MvPolynomial.aeval x P := by
    let inc := IsScalarTower.toAlgHom ℤ L K
    have hg : inc.comp (MvPolynomial.aeval y) = MvPolynomial.aeval x := by
      rw [MvPolynomial.comp_aeval]
      rfl
    exact DFunLike.congr_fun hg P
  apply integral_pole_residue_of_finite_extension den num target y m hm
  · apply Subtype.ext
    change ((MvPolynomial.aeval y den : L) : K) = 0
    exact (hchange den).trans hd
  · intro h
    exact hn ((hchange num).symm.trans (congrArg (fun z : L => (z : K)) h))
  · intro h
    exact ht ((hchange target).symm.trans (congrArg (fun z : L => (z : K)) h))

private theorem int_polynomial_pair_of_rational {σ : Type*} (a b : MvPolynomial σ ℚ) :
    ∃ (A B : MvPolynomial σ ℤ) (d : ℤ), d ≠ 0 ∧
      MvPolynomial.map (algebraMap ℤ ℚ) A = MvPolynomial.C (d : ℚ)*a ∧
      MvPolynomial.map (algebraMap ℤ ℚ) B = MvPolynomial.C (d : ℚ)*b := by
  obtain ⟨d,hd,A,hA⟩ := mvPolynomial_clear_denominator (R := ℤ) a
  obtain ⟨e,he,B,hB⟩ := mvPolynomial_clear_denominator (R := ℤ) b
  refine ⟨MvPolynomial.C e*A,MvPolynomial.C d*B,d*e,mul_ne_zero hd he,?_ ,?_⟩
  · rw [map_mul, MvPolynomial.map_C, hA, Int.cast_mul, MvPolynomial.C_mul]
    change MvPolynomial.C (e : ℚ)*(MvPolynomial.C (d : ℚ)*a) = _
    ring
  · rw [map_mul, MvPolynomial.map_C, hB, Int.cast_mul, MvPolynomial.C_mul]
    change MvPolynomial.C (d : ℚ)*(MvPolynomial.C (e : ℚ)*b) = _
    rw [mul_assoc]

/-- A rational inverse coordinate with a genuine pole has an integral
numerator and denominator whose quotient is excluded by congruences at
arbitrarily fresh primes. The same residue preserves a test coordinate. -/
theorem rational_pole_has_integral_residues {σ ι : Type*} [Fintype σ]
    (H : ι → MvPolynomial σ ℤ)
    (hH : ∀ p : MvPolynomial σ ℚ, Prime p → ∃ j, ¬ p ∣ MvPolynomial.map (algebraMap ℤ ℚ) (H j))
    (x : FractionRing (MvPolynomial σ ℚ))
    (hx : x ∉ Set.range (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))) :
    ∃ A B : MvPolynomial σ ℤ, B ≠ 0 ∧
      algebraMap _ _ (MvPolynomial.map (algebraMap ℤ ℚ) A) /
        algebraMap _ _ (MvPolynomial.map (algebraMap ℤ ℚ) B) = x ∧
      ∀ m : ℤ, m ≠ 0 → ∃ (p : ℕ) (r : σ → ℤ) (j : ι),
        p.Prime ∧ ¬ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ B.eval r ∧
          ¬ (p : ℤ) ∣ A.eval r ∧ ¬ (p : ℤ) ∣ (H j).eval r := by
  obtain ⟨a,b,p,hp,hpb,hpa,hb,hfrac⟩ := fraction_nonpolynomial_has_pole x hx
  obtain ⟨s,hsb,hsa,j,hsj⟩ := exists_algebraic_pole_witness (K := AlgebraicClosure ℚ)
    (fun j => MvPolynomial.map (algebraMap ℤ ℚ) (H j)) p a b hp hpb hpa (hH p hp)
  obtain ⟨A,B,d,hd,hA,hB⟩ := int_polynomial_pair_of_rational a b
  have hc : (MvPolynomial.C (d : ℚ) : MvPolynomial σ ℚ) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  have hb' : B ≠ 0 := by
    intro hz
    exact mul_ne_zero hc hb (by rw [← hB, hz, map_zero])
  let F := FractionRing (MvPolynomial σ ℚ)
  let f := algebraMap (MvPolynomial σ ℚ) F
  have hdc : f (MvPolynomial.C (d : ℚ)) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective _ F)).mpr hc
  refine ⟨A,B,hb',?_,fun m hm => ?_⟩
  · change f (MvPolynomial.map (algebraMap ℤ ℚ) A) /
      f (MvPolynomial.map (algebraMap ℤ ℚ) B) = x
    rw [hA, hB, map_mul, map_mul, mul_div_mul_left _ _ hdc]
    exact hfrac
  · have hmap (P : MvPolynomial σ ℤ) :
        MvPolynomial.aeval s (MvPolynomial.map (algebraMap ℤ ℚ) P) = MvPolynomial.aeval s P := by
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq ℤ ℚ (AlgebraicClosure ℚ)]
    have hdK : (d : AlgebraicClosure ℚ) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)) (algebraMap ℚ _).injective).mpr
        (Int.cast_ne_zero.mpr hd)
    have sb : MvPolynomial.aeval s B = 0 := by
      rw [← hmap, hB]
      simp [hsb]
    have sa : MvPolynomial.aeval s A ≠ 0 := by
      rw [← hmap, hA, map_mul, MvPolynomial.aeval_C, map_intCast]
      exact mul_ne_zero hdK hsa
    obtain ⟨q,r,hq,hqm,hden,hnum,htarget⟩ := integral_pole_residue_of_algebraic_extension
      B A (H j) s m hm sb sa (hmap _ ▸ hsj)
    exact ⟨q,r,j,hq,hqm,hden,hnum,htarget⟩

/-- A quotient representation used by the pole obstruction gives a
cross-multiplied identity at every integer point where a second
representation of the same inverse coordinate is defined. -/
theorem integral_cross_multiply_of_equal_inverse {σ : Type*}
    (A B : MvPolynomial σ ℤ) (C D : MvPolynomial σ ℚ)
    (hB : B ≠ 0) (hD : D ≠ 0)
    (h : let F := FractionRing (MvPolynomial σ ℚ);
      algebraMap _ F (MvPolynomial.map (algebraMap ℤ ℚ) A) /
          algebraMap _ F (MvPolynomial.map (algebraMap ℤ ℚ) B) =
        algebraMap _ F C / algebraMap _ F D)
    (s : σ → ℤ) (u : ℤ) (hs : D.eval (fun i => (s i : ℚ)) ≠ 0)
    (hu : C.eval (fun i => (s i : ℚ)) = D.eval (fun i => (s i : ℚ)) * (u : ℚ)) :
    A.eval s = B.eval s * u := by
  let g := MvPolynomial.map (σ := σ) (algebraMap ℤ ℚ)
  let F := FractionRing (MvPolynomial σ ℚ)
  let f := algebraMap (MvPolynomial σ ℚ) F
  have hgi := MvPolynomial.map_injective (σ := σ) (algebraMap ℤ ℚ) (Int.cast_injective (α := ℚ))
  have hfi := IsFractionRing.injective (MvPolynomial σ ℚ) F
  have hB' : f (g B) ≠ 0 := (map_ne_zero_iff (f.comp g) (hfi.comp hgi)).mpr hB
  have hD' : f D ≠ 0 := (map_ne_zero_iff f hfi).mpr hD
  change f (g A) / f (g B) = f C / f D at h
  have he : g A * D = C * g B := hfi (by
    simpa only [map_mul] using (div_eq_div_iff hB' hD').mp h)
  let ev := MvPolynomial.eval (fun i => (s i : ℚ))
  have hs' (P : MvPolynomial σ ℤ) : ev (g P) = (P.eval s : ℚ) := by
    exact (MvPolynomial.eval_map (algebraMap ℤ ℚ) _ _).trans
      (MvPolynomial.eval₂_comp (algebraMap ℤ ℚ) s P).symm
  have hpoint := congrArg ev he
  change ev (g A * D) = ev (C * g B) at hpoint
  simp only [map_mul, hs'] at hpoint
  change ev C = ev D * (u : ℚ) at hu
  rw [hu] at hpoint
  have hh : (A.eval s : ℚ) * ev D = ((B.eval s : ℚ) * (u : ℚ)) * ev D := by
    calc
      _ = (ev D * (u : ℚ)) * (B.eval s : ℚ) := hpoint
      _ = _ := by ring
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_mul]
  exact mul_right_cancel₀ hs hh

end FourCubes.Minimum

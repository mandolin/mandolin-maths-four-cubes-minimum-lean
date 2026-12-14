module

public import FourCubes.MinimumRationalFunctionField
public import FourCubes.MinimumGcdNormalization
public import FourCubes.MinimumQuadraticDescent
public import FourCubes.MinimumBranchDegree
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

namespace FourCubes.Minimum

open MvPolynomial

abbrev RationalTableAux.E := Eisenstein.IntegerRing
open RationalTableAux
abbrev RationalTableAux.K := MinimumRationalEisenstein
abbrev RationalTableAux.B := MvPolynomial TestVariable K
abbrev RationalTableAux.L := FractionRing B
abbrev RationalTableAux.F := MinimumOrdinaryFunctionField

def RationalTableAux.instCharZero : CharZero K := Algebra.charZero_of_charZero ℚ K
attribute [local instance] RationalTableAux.instCharZero

-- Use the inherited localization algebra consistently in this module.
-- A generic proof avoids choosing another instance by reducing concrete fields.
attribute [local instance 2000] OreLocalization.instAlgebra

theorem RationalTableAux.ratTowerOfAlgebras (A D : Type*) [CommSemiring A] [Semiring D]
    [Algebra ℚ A] [Algebra A D] [Algebra ℚ D] : IsScalarTower ℚ A D :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

instance RationalTableAux.ratScalarTower : IsScalarTower ℚ K L := by
  exact @RationalTableAux.ratTowerOfAlgebras K L _ _ _ _ _

noncomputable def RationalTableAux.ratAlgEquivOfRingEquiv {A D : Type*}
    [Semiring A] [Semiring D] [Algebra ℚ A] [Algebra ℚ D]
    (r : A ≃+* D) : A ≃ₐ[ℚ] D :=
  { r with commutes' := fun c => r.toRingHom.map_rat_algebraMap c }

-- Work over an abstract coefficient field, where the competing special
-- rational-algebra instance cannot enter elaboration. Only the resulting
-- ring equivalence crosses the boundary to the concrete rational case.
noncomputable def RationalTableAux.independentGeneratorsRingEquiv
    {k D I : Type*} [Field k] [Field D] [Algebra k D]
    {x : I → D} {T : IntermediateField k D}
    (hx : AlgebraicIndependent k x)
    (hT : IntermediateField.adjoin k (Set.range x) = T) :
    FractionRing (MvPolynomial I k) ≃+* T :=
  (hx.aevalEquivField.trans (IntermediateField.equivOfEq hT)).toRingEquiv

noncomputable abbrev RationalTableAux.j : F →+* L := minimumOrdinaryFieldEmbedding K
noncomputable abbrev RationalTableAux.qinc : MinimumOrdinaryPolynomial →+* F := algebraMap _ _
noncomputable abbrev RationalTableAux.kinc : B →+* L := algebraMap _ _
noncomputable abbrev RationalTableAux.ιK : K →+* L := algebraMap _ _
abbrev RationalTableAux.ωK : K := QuadraticAlgebra.omega
noncomputable abbrev RationalTableAux.ωL : L := ιK ωK

private theorem rational_cast_hom_eq : Rat.castHom K = algebraMap ℚ K := Subsingleton.elim _ _

private theorem omega_relation_K : ωK^2 + ωK + 1 = 0 := by
  have hre : (1 : K).re = 1 := rfl
  have him : (1 : K).im = 0 := rfl
  apply QuadraticAlgebra.ext <;> norm_num [ωK,pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk,hre,him]

theorem MinimumRationalTableFieldProof_omega_relation_L : ωL^2 + ωL + 1 = 0 := by
  simpa only [map_pow,map_add,map_one,map_zero] using congrArg ιK omega_relation_K

theorem MinimumRationalTableFieldProof_omega_outside_rational_functions : ωL ∉ Set.range j := by
  rintro ⟨z,hz⟩
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective MinimumOrdinaryPolynomial z
  let g := map (σ := TestVariable) (Rat.castHom K)
  have hgi : Function.Injective g := map_injective _ Rat.cast_injective
  have hki := IsFractionRing.injective B L
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hb1 : kinc (g b) ≠ 0 := (map_ne_zero_iff (kinc.comp g) (hki.comp hgi)).mpr hb0
  rw [map_div₀, minimum_ordinary_field_embedding_polynomial, minimum_ordinary_field_embedding_polynomial] at hz
  have hpoly : g a = C ωK*g b := by
    apply hki
    have hes : kinc (C ωK) = ωL := by
      exact (IsScalarTower.toAlgHom K B L).commutes ωK
    rw [map_mul,hes]
    exact (div_eq_iff hb1).mp hz
  apply hb0
  ext m
  have him := congrArg (fun p : B => (p.coeff m).im) hpoly
  simpa [g, coeff_C_mul, coeff_map, rational_cast_hom_eq, QuadraticAlgebra.algebraMap_eq,
    QuadraticAlgebra.im_mul, ωK] using him.symm

private theorem rational_coordinate_recombine (p : B) :
    map (algebraMap ℚ K) (coordinatePolynomial false p) +
      C ωK * map (algebraMap ℚ K) (coordinatePolynomial true p) = p := by
  classical
  simp only [coordinatePolynomial, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial,
    ← Finset.sum_add_distrib, ← map_add]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hh := QuadraticAlgebra.mk_eq_add_smul_omega (a := (-1 : ℚ)) (b := (-1 : ℚ))
    (p.coeff m).re (p.coeff m).im
  change algebraMap ℚ K (p.coeff m).re + ωK*algebraMap ℚ K (p.coeff m).im = p.coeff m
  rw [mul_comm ωK]
  exact (by simpa only [ωK,Algebra.smul_def] using hh.symm)

private theorem canonical_gcd_map {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (f : E →+* K₁) (g : K₁ →+* K₂) (r : Fin 11) :
    map g (minimumTestCanonicalGcd f r) = minimumTestCanonicalGcd (g.comp f) r := by
  cases hline : (minimumGcdRow r).linePair with
  | none =>
    cases hd : (minimumGcdRow r).doublePoint <;> simp [minimumTestCanonicalGcd,hline,hd]
  | some pair =>
    obtain ⟨i,j⟩ := pair
    simp only [minimumTestCanonicalGcd,hline]
    have hpoint (i : Fin 6) (k : Fin 3) : g (basePointCoordinate (f QuadraticAlgebra.omega) i k) =
        basePointCoordinate ((g.comp f) QuadraticAlgebra.omega) i k := by
      fin_cases k <;> simp [basePointCoordinate, minimumBasePointValue, eisensteinValue]
    have hcoeff (i j : Fin 6) (k : Fin 3) : g (minimumLineCoefficients (f QuadraticAlgebra.omega) i j k) =
        minimumLineCoefficients ((g.comp f) QuadraticAlgebra.omega) i j k := by
      fin_cases k <;> simp [minimumLineCoefficients, minimumBasePointValue, eisensteinValue]
    simp only [minimumLinePolynomial, map_add, map_mul, map_sum, map_prod, map_C, map_X, hpoint,hcoeff]

noncomputable abbrev RationalTableAux.f : E →+* K := minimumRationalEmbedding.comp (algebraMap E (FractionRing E))

private theorem f_omega : f QuadraticAlgebra.omega = ωK := by
  simp [f, ωK, minimumRationalEmbedding_integral, QuadraticAlgebra.omega]

private theorem f_injective : Function.Injective f :=
  minimumRationalEmbedding.injective.comp (IsFractionRing.injective E (FractionRing E))

noncomputable abbrev RationalTableAux.inc : B →ₐ[K] L := minimumOrdinaryFunctionInclude ωK

private theorem omega_square_ne : ωK ≠ ωK^2 := by
  intro h
  have hi := congrArg QuadraticAlgebra.im h
  norm_num [ωK,pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk] at hi

private theorem inc_injective : Function.Injective inc :=
  minimum_ordinary_function_include_injective ωK omega_square_ne

noncomputable abbrev RationalTableAux.b (r : Fin 11) (k : Bool) : F :=
  qinc (minimumTestRationalTable r k)

private theorem gcd_row_image (r : Fin 11) :
    inc (minimumTestCanonicalGcd f r) = j (b r false) + j (b r true)*ωL := by
  let p := minimumTestCanonicalGcd (algebraMap E (FractionRing E)) r
  let p' := map minimumRationalEmbedding
    (minimumOrdinarySubstitution ((algebraMap E (FractionRing E)) QuadraticAlgebra.omega) p)
  have h : p' = minimumOrdinarySubstitution ωK (minimumTestCanonicalGcd f r) := by
    have hmap := DFunLike.congr_fun (minimumOrdinarySubstitution_map_ring minimumRationalEmbedding
      ((algebraMap E (FractionRing E)) QuadraticAlgebra.omega)) p
    change p' = minimumOrdinarySubstitution (f QuadraticAlgebra.omega) (map minimumRationalEmbedding p) at hmap
    simpa only [p,canonical_gcd_map,f_omega] using hmap
  have hq := congrArg kinc (rational_coordinate_recombine p')
  simp only [map_add,map_mul] at hq
  have hc : kinc (C ωK) = ωL := (IsScalarTower.toAlgHom K B L).commutes ωK
  simp only [b,minimumTestRationalTable,minimum_ordinary_field_embedding_polynomial,rational_cast_hom_eq]
  change kinc (minimumOrdinarySubstitution ωK (minimumTestCanonicalGcd f r)) =
    kinc (map (algebraMap ℚ K) (coordinatePolynomial false p')) +
      kinc (map (algebraMap ℚ K) (coordinatePolynomial true p'))*ωL
  rw [← h, ← hq, hc, mul_comm ωL]

theorem MinimumRationalTableFieldProof_j_algebraMap (c : ℚ) : j (algebraMap ℚ F c) = ιK (algebraMap ℚ K c) := by
  calc
    j (algebraMap ℚ F c) = algebraMap ℚ L c := j.map_rat_algebraMap c
    _ = ιK (algebraMap ℚ K c) := (ιK.map_rat_algebraMap c).symm

noncomputable def RationalTableAux.scalarExtension (S : IntermediateField ℚ F) : IntermediateField K L :=
  (quadraticCoefficientSubfield j ωL MinimumRationalTableFieldProof_omega_relation_L MinimumRationalTableFieldProof_omega_outside_rational_functions
    S.toSubfield).toIntermediateField fun c => by
      refine ⟨algebraMap ℚ F c.re,S.algebraMap_mem _,algebraMap ℚ F c.im,S.algebraMap_mem _,?_⟩
      rw [MinimumRationalTableFieldProof_j_algebraMap,MinimumRationalTableFieldProof_j_algebraMap, ← map_mul, ← map_add]
      congr 1
      simpa [ωK,Algebra.smul_def] using
        (QuadraticAlgebra.mk_eq_add_smul_omega (a := (-1 : ℚ)) (b := (-1 : ℚ)) c.re c.im)

private theorem mem_scalarExtension (S : IntermediateField ℚ F) (a b : F) :
    j a+j b*ωL ∈ scalarExtension S ↔ a ∈ S ∧ b ∈ S :=
  mem_quadratic_coefficient_subfield j ωL MinimumRationalTableFieldProof_omega_relation_L MinimumRationalTableFieldProof_omega_outside_rational_functions
    S.toSubfield a b

private theorem scalarExtension_mem_image (S : IntermediateField ℚ F) (a : F) :
    j a ∈ scalarExtension S ↔ a ∈ S := by
  simpa only [map_zero,zero_mul,add_zero,S.zero_mem,and_true] using
    mem_scalarExtension S a 0

noncomputable abbrev RationalTableAux.e (i : Fin 6) : F := qinc (X (.inl i))
noncomputable abbrev RationalTableAux.y (i : Fin 6) : F := qinc (X (.inr (.inl i)))

private theorem j_X (i : TestVariable) : j (qinc (X i)) = kinc (X i) := by
  rw [minimum_ordinary_field_embedding_polynomial,map_X]

private theorem inc_e (i : Fin 6) : inc (X (.inl i)) =
    j (e (ordinaryRealSlot i)) + ιK (ordinaryPairRoot ωK i)*j (e (ordinaryImaginarySlot i)) := by
  change kinc (minimumOrdinarySubstitution ωK (X (.inl i))) = _
  rw [minimumOrdinarySubstitution_e,map_add,map_mul, ← j_X, ← j_X]
  rfl

private theorem inc_y (i : Fin 6) : inc (X (.inr (.inl i))) =
    j (y (ordinaryRealSlot i)) + ιK (ordinaryPairRoot ωK i)*j (y (ordinaryImaginarySlot i)) := by
  change kinc (minimumOrdinarySubstitution ωK (X (.inr (.inl i)))) = _
  rw [minimumOrdinarySubstitution_y,map_add,map_mul, ← j_X, ← j_X]
  rfl

private theorem inc_z (i : Fin 3) : inc (X (.inr (.inr i))) = j (qinc (X (.inr (.inr i)))) := by
  change kinc (minimumOrdinarySubstitution ωK (X (.inr (.inr i)))) = _
  rw [minimumOrdinarySubstitution_z,j_X]

private theorem inc_U (k : Fin 3) :
    minimumShiftedCoordinate ωK inc k = j (minimumOrdinaryShiftedCoordinate k) := by
  simpa only [f_omega] using (minimum_ordinary_shifted_coordinate_image f f_injective k).symm

private theorem ordinary_e_of_conjugate_e (S : IntermediateField ℚ F)
    (h : ∀ i : Fin 6, inc (X (.inl i)) ∈ scalarExtension S) : ∀ i, e i ∈ S := by
  have hpair (i k : Fin 6) (hr : ordinaryRealSlot i = i) (hi : ordinaryImaginarySlot i = k)
      (hroot : ordinaryPairRoot ωK i = ωK) : e i ∈ S ∧ e k ∈ S := by
    apply (mem_scalarExtension S _ _).mp
    have hh := h i
    rwa [inc_e,hr,hi,hroot,mul_comm ωL] at hh
  have h01 := hpair 0 1 rfl rfl rfl
  have h23 := hpair 2 3 rfl rfl rfl
  have h45 := hpair 4 5 rfl rfl rfl
  intro i
  fin_cases i
  · exact h01.1
  · exact h01.2
  · exact h23.1
  · exact h23.2
  · exact h45.1
  · exact h45.2

/-- The rational function field of the actual twenty-two table components. -/
noncomputable def minimumRationalTableField : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ (Set.range (fun i : Fin 11 × Bool => b i.1 i.2))

/-- The rational table field is exactly the field generated by the six
ordinary e coefficients and the three rational shifted coordinates. -/
theorem minimum_rational_table_field :
    minimumRationalTableField =
      IntermediateField.adjoin ℚ (Set.range e ∪ Set.range minimumOrdinaryShiftedCoordinate) := by
  let S := IntermediateField.adjoin ℚ (Set.range e ∪ Set.range minimumOrdinaryShiftedCoordinate)
  let T := minimumRationalTableField
  have hfields := minimum_test_canonical_function_field f f_injective inc inc_injective
  rw [f_omega] at hfields
  apply le_antisymm
  · have he (i : Fin 6) : inc (X (.inl i)) ∈ scalarExtension S := by
      rw [inc_e]
      have hq (i : Fin 6) : j (e i) ∈ scalarExtension S :=
        (scalarExtension_mem_image S _).mpr (IntermediateField.subset_adjoin _ _ (Or.inl ⟨i,rfl⟩))
      exact (scalarExtension S).add_mem (hq _)
        ((scalarExtension S).mul_mem ((scalarExtension S).algebraMap_mem _) (hq _))
    have hU (i : Fin 3) : minimumShiftedCoordinate ωK inc i ∈ scalarExtension S := by
      rw [inc_U]
      exact (scalarExtension_mem_image S _).mpr (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i,rfl⟩))
    have h₁ : IntermediateField.adjoin K (Set.range (inc ∘ minimumTestCanonicalGcd f)) ≤
        scalarExtension S := by
      rw [hfields]
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact he i
      · exact hU i
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨r,k⟩,rfl⟩
    have hr := h₁ (IntermediateField.subset_adjoin _ _ (⟨r,rfl⟩ :
      inc (minimumTestCanonicalGcd f r) ∈ Set.range (inc ∘ minimumTestCanonicalGcd f)))
    rw [gcd_row_image,mem_scalarExtension] at hr
    cases k
    · exact hr.1
    · exact hr.2
  · have hb (r : Fin 11) (k : Bool) : b r k ∈ T :=
      IntermediateField.subset_adjoin _ _ ⟨(r,k),rfl⟩
    have h₂ : IntermediateField.adjoin K
        (Set.range (fun i : Fin 6 => inc (X (.inl i))) ∪
          Set.range (minimumShiftedCoordinate ωK inc)) ≤ scalarExtension T := by
      rw [← hfields]
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨r,rfl⟩
      change inc (minimumTestCanonicalGcd f r) ∈ scalarExtension T
      rw [gcd_row_image,mem_scalarExtension]
      exact ⟨hb r false,hb r true⟩
    have he (i : Fin 6) : inc (X (.inl i)) ∈ scalarExtension T :=
      h₂ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨i,rfl⟩))
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ordinary_e_of_conjugate_e T he i
    · have hh : minimumShiftedCoordinate ωK inc i ∈ scalarExtension T :=
        h₂ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i,rfl⟩))
      change minimumOrdinaryShiftedCoordinate i ∈ T
      rw [inc_U] at hh
      exact (scalarExtension_mem_image T _).mp hh

/-- The fifteen ordinary coordinates with U in place of Z. -/
noncomputable def minimumOrdinaryCoordinates : TestVariable → F
  | .inl i => e i
  | .inr (.inl i) => y i
  | .inr (.inr k) => minimumOrdinaryShiftedCoordinate k

noncomputable def RationalTableAux.conjugateCoordinates : TestVariable → L
  | .inl i => inc (X (.inl i))
  | .inr (.inl i) => inc (X (.inr (.inl i)))
  | .inr (.inr k) => minimumShiftedCoordinate ωK inc k

private theorem conjugate_coordinates_independent : AlgebraicIndependent K conjugateCoordinates := by
  let inc₀ := IsScalarTower.toAlgHom K B L
  let ψ : L →ₐ[K] L := IsFractionRing.liftAlgHom (K := L) inc_injective
  have hψ (P : B) : ψ (inc₀ P) = inc P := IsFractionRing.lift_algebraMap inc_injective P
  have hU (k : Fin 3) : ψ (minimumShiftedCoordinate ωK inc₀ k) = minimumShiftedCoordinate ωK inc k := by
    simp only [minimumShiftedCoordinate, map_add, map_sum, map_mul,map_div₀,hψ,ψ.commutes]
  have h := (minimum_shifted_variables_independent f).map (f := ψ) ψ.injective.injOn
  rw [f_omega] at h
  have heq : ψ ∘ (fun i : TestVariable => match i with
      | .inl j => inc₀ (X (.inl j))
      | .inr (.inl j) => inc₀ (X (.inr (.inl j)))
      | .inr (.inr k) => minimumShiftedCoordinate ωK inc₀ k) = conjugateCoordinates := by
    funext i
    rcases i with i | (i | i)
    · exact hψ _
    · exact hψ _
    · exact hU _
  rw [← heq]
  exact h

private theorem ordinary_coordinates_independent_over_eisenstein :
    AlgebraicIndependent K (j ∘ minimumOrdinaryCoordinates) := by
  let w := j ∘ minimumOrdinaryCoordinates
  let α := minimumOrdinarySubstitution ωK
  have hcomp : (aeval w).toRingHom.comp α = (aeval conjugateCoordinates).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change aeval w (α (C c)) = aeval conjugateCoordinates (C c)
      rw [show α (C c) = C c from eval₂Hom_C _ _ _, aeval_C,aeval_C]
    · intro i
      change aeval w (α (X i)) = aeval conjugateCoordinates (X i)
      rw [aeval_X]
      rcases i with i | (i | i)
      · change aeval w (minimumOrdinarySubstitution ωK (X (.inl i))) = inc (X (.inl i))
        rw [minimumOrdinarySubstitution_e,map_add,map_mul,aeval_X,aeval_X,aeval_C,inc_e]
        rfl
      · change aeval w (minimumOrdinarySubstitution ωK (X (.inr (.inl i)))) = inc (X (.inr (.inl i)))
        rw [minimumOrdinarySubstitution_y,map_add,map_mul,aeval_X,aeval_X,aeval_C,inc_y]
        rfl
      · change aeval w (minimumOrdinarySubstitution ωK (X (.inr (.inr i)))) =
          minimumShiftedCoordinate ωK inc i
        rw [minimumOrdinarySubstitution_z,aeval_X,inc_U]
        rfl
  have h : Function.Injective ((aeval w).toRingHom.comp α) :=
    hcomp.symm ▸ algebraicIndependent_iff_injective_aeval.mp conjugate_coordinates_independent
  have hα : Function.Surjective α := (minimumOrdinarySubstitutionEquiv ωK omega_square_ne).surjective
  exact algebraicIndependent_iff_injective_aeval.mpr
    (Function.Injective.of_comp_right (f := aeval w) (g := α) h hα)

noncomputable def RationalTableAux.rationalFunctionAlgEmbedding : F →ₐ[ℚ] L where
  toRingHom := j
  commutes' c := (MinimumRationalTableFieldProof_j_algebraMap c).trans (IsScalarTower.algebraMap_apply ℚ K L c).symm

theorem minimum_ordinary_coordinates_independent : AlgebraicIndependent ℚ minimumOrdinaryCoordinates :=
  (ordinary_coordinates_independent_over_eisenstein.restrictScalars
    (algebraMap ℚ K).injective).of_comp rationalFunctionAlgEmbedding

private theorem all_ordinary_coordinates_generate :
    IntermediateField.adjoin ℚ
      ((Set.range e ∪ Set.range minimumOrdinaryShiftedCoordinate) ∪ Set.range y) = ⊤ := by
  let S := IntermediateField.adjoin ℚ
    ((Set.range e ∪ Set.range minimumOrdinaryShiftedCoordinate) ∪ Set.range y)
  let S' := scalarExtension S
  have he (i : Fin 6) : inc (X (.inl i)) ∈ S' := by
    rw [inc_e]
    have he' (i : Fin 6) : j (e i) ∈ S' := (scalarExtension_mem_image S _).mpr
      (IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨i,rfl⟩)))
    exact S'.add_mem (he' _) (S'.mul_mem (S'.algebraMap_mem _) (he' _))
  have hy (i : Fin 6) : inc (X (.inr (.inl i))) ∈ S' := by
    rw [inc_y]
    have hy' (i : Fin 6) : j (y i) ∈ S' := (scalarExtension_mem_image S _).mpr
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i,rfl⟩))
    exact S'.add_mem (hy' _) (S'.mul_mem (S'.algebraMap_mem _) (hy' _))
  have hu (k : Fin 3) : minimumShiftedCoordinate ωK inc k ∈ S' := by
    rw [inc_U]
    exact (scalarExtension_mem_image S _).mpr
      (IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨k,rfl⟩)))
  have hX (i : TestVariable) : inc (X i) ∈ S' := by
    rcases i with i | (i | k)
    · exact he i
    · exact hy i
    · let shift := ∑ j : Fin 6, algebraMap K L (basePointCoordinate ωK j k) *
          inc (X (.inr (.inl j))) / inc (X (.inl j))
      have hShift : shift ∈ S' := sum_mem fun i _ =>
        S'.div_mem (S'.mul_mem (S'.algebraMap_mem _) (hy i)) (he i)
      have h := S'.sub_mem (hu k) hShift
      change inc (X (.inr (.inr k))) + shift - shift ∈ S' at h
      rwa [add_sub_cancel_right] at h
  have hinc (P : B) : inc P ∈ S' := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      change inc (algebraMap K B c) ∈ S'
      rw [inc.commutes]
      exact S'.algebraMap_mem c
    | add P Q hP hQ =>
      rw [map_add]
      exact S'.add_mem hP hQ
    | mul_X P i hP =>
      rw [map_mul]
      exact S'.mul_mem hP (hX i)
  have hkinc (P : B) : kinc P ∈ S' := by
    obtain ⟨Q,hQ⟩ := (minimumOrdinarySubstitutionEquiv ωK omega_square_ne).surjective P
    exact hQ ▸ hinc Q
  apply top_unique
  intro z _
  apply (scalarExtension_mem_image S z).mp
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective MinimumOrdinaryPolynomial z
  rw [map_div₀,minimum_ordinary_field_embedding_polynomial,minimum_ordinary_field_embedding_polynomial]
  exact S'.div_mem (hkinc _) (hkinc _)

/-- The table and the six ordinary y coefficients generate the full test
function field. The y coefficients are a free transcendental basis over
the table field. -/
theorem minimum_rational_table_pure_extension_data :
    let coords := Sum.elim e minimumOrdinaryShiftedCoordinate
    AlgebraicIndependent ℚ (Sum.elim y coords) ∧
      IntermediateField.adjoin ℚ (Set.range coords) = minimumRationalTableField ∧
      IntermediateField.adjoin ℚ (Set.range coords ∪ Set.range y) = ⊤ := by
  dsimp only
  let d : Fin 6 ⊕ (Fin 6 ⊕ Fin 3) → TestVariable :=
    Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  have hd : Function.Injective d := by
    rintro (i | (i | i)) (k | (k | k)) h <;> simp [d] at h ⊢ <;> exact h
  have hi : AlgebraicIndependent ℚ (Sum.elim y (Sum.elim e minimumOrdinaryShiftedCoordinate)) := by
    convert minimum_ordinary_coordinates_independent.comp d hd using 1
    funext i
    rcases i with i | (i | i) <;> rfl
  have hrange : Set.range (Sum.elim e minimumOrdinaryShiftedCoordinate) =
      Set.range e ∪ Set.range minimumOrdinaryShiftedCoordinate := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      rcases i with i | i
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨Sum.inl i,rfl⟩
      · exact ⟨Sum.inr i,rfl⟩
  refine ⟨hi, ?_, ?_⟩
  · rw [hrange,minimum_rational_table_field]
  · rw [hrange,all_ordinary_coordinates_generate]

/-- The rational table field itself is a rational function field in
six ordinary e coordinates and three shifted coordinates. -/
noncomputable def minimum_rational_table_nine_variables :
    FractionRing (MvPolynomial (Fin 6 ⊕ Fin 3) ℚ) ≃ₐ[ℚ] minimumRationalTableField := by
  obtain ⟨hi,heq,_⟩ := minimum_rational_table_pure_extension_data
  have h := hi.comp Sum.inr Sum.inr_injective
  let r := RationalTableAux.independentGeneratorsRingEquiv h heq
  exact @RationalTableAux.ratAlgEquivOfRingEquiv _ _ _ _ _ _ r

/-- The ordinary ambient function field is a rational function field in
the six remaining variables over the actual rational table field. -/
noncomputable def minimum_rational_table_pure_extension :
    FractionRing (MvPolynomial (Fin 6) minimumRationalTableField) ≃ₐ[minimumRationalTableField] F := by
  obtain ⟨hi,heq,hgen⟩ := minimum_rational_table_pure_extension_data
  rw [← heq]
  exact rational_function_extension_of_independent_generators _ _ hi hgen

/-- Pulling a monic branch polynomial back from the table to the
ordinary test family preserves irreducibility and degree. -/
theorem monic_irreducible_map_minimum_rational_table
    (P : Polynomial minimumRationalTableField) (hm : P.Monic) (hi : Irreducible P) :
    Irreducible (P.map (algebraMap minimumRationalTableField F)) ∧
      (P.map (algebraMap minimumRationalTableField F)).natDegree = P.natDegree :=
  monic_irreducible_map_of_pure_extension minimum_rational_table_pure_extension P hm hi

/-- After pulling back a monic irreducible branch polynomial, clear all
its coefficients with one nonzero polynomial. Irreducibility and
degree refer to the ordinary test function field. -/
theorem minimum_rational_table_pullback_clear_denominators
    (P : Polynomial minimumRationalTableField) (hm : P.Monic) (hi : Irreducible P) :
    ∃ (d : MinimumOrdinaryPolynomial) (Q : Polynomial MinimumOrdinaryPolynomial),
      d ≠ 0 ∧ Q.map qinc =
        Polynomial.C (qinc d) * P.map (algebraMap minimumRationalTableField F) ∧
      Irreducible (Q.map qinc) ∧ Q.natDegree = P.natDegree := by
  let f := P.map (algebraMap minimumRationalTableField F)
  let M := nonZeroDivisors MinimumOrdinaryPolynomial
  let Q := IsLocalization.integerNormalization M f
  obtain ⟨d,hd,hQ⟩ := IsLocalization.integerNormalization_spec M f
  have hd₀ : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hmap : Q.map qinc = Polynomial.C (qinc d) * f := by
    rwa [← algebraMap_smul F d f, Polynomial.smul_eq_C_mul] at hQ
  obtain ⟨hfi,hfd⟩ := monic_irreducible_map_minimum_rational_table P hm hi
  have hd' : qinc d ≠ 0 :=
    (map_ne_zero_iff qinc (IsFractionRing.injective MinimumOrdinaryPolynomial F)).mpr hd₀
  refine ⟨d,Q,hd₀,hmap,?_,?_⟩
  · rw [hmap,irreducible_isUnit_mul (hd'.isUnit.map Polynomial.C)]
    exact hfi
  · rw [← Polynomial.natDegree_map_eq_of_injective
      (IsFractionRing.injective MinimumOrdinaryPolynomial F) Q, hmap,Polynomial.natDegree_C_mul hd']
    exact hfd

noncomputable abbrev RationalTableAux.eisensteinTableField :=
  IntermediateField.adjoin K (Set.range (inc ∘ minimumTestCanonicalGcd f))

private theorem rational_table_mem_eisenstein_table (z : F) (hz : z ∈ minimumRationalTableField) :
    j z ∈ eisensteinTableField := by
  let T := eisensteinTableField
  have hshift := minimum_test_canonical_function_field f f_injective inc inc_injective
  rw [f_omega] at hshift
  have he (i : Fin 6) : inc (X (.inl i)) ∈ T := by
    change inc (X (.inl i)) ∈ eisensteinTableField
    rw [show eisensteinTableField = _ from hshift]
    exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i,rfl⟩)
  have hu (k : Fin 3) : j (minimumOrdinaryShiftedCoordinate k) ∈ T := by
    change j (minimumOrdinaryShiftedCoordinate k) ∈ eisensteinTableField
    rw [← inc_U,show eisensteinTableField = _ from hshift]
    exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨k,rfl⟩)
  let δ : L := ιK (ωK - ωK^2)
  have hd : δ ≠ 0 := (map_ne_zero_iff ιK ιK.injective).mpr (sub_ne_zero.mpr omega_square_ne)
  have hpair (i j' : Fin 6)
      (hri : ordinaryRealSlot i = i) (hii : ordinaryImaginarySlot i = j')
      (hrj : ordinaryRealSlot j' = i) (hij : ordinaryImaginarySlot j' = j')
      (hωi : ordinaryPairRoot ωK i = ωK) (hωj : ordinaryPairRoot ωK j' = ωK^2) :
      j (e i) ∈ T ∧ j (e j') ∈ T := by
    have h₁ := he i
    have h₂ := he j'
    rw [inc_e, hri,hii,hωi] at h₁
    rw [inc_e, hrj,hij,hωj] at h₂
    have hb : j (e j') ∈ T := by
      have hm := T.div_mem (T.sub_mem h₁ h₂) (T.algebraMap_mem (ωK - ωK^2))
      have heq : (j (e i) + ωL*j (e j') - (j (e i) + ιK (ωK^2)*j (e j')))/δ = j (e j') := by
        apply (div_eq_iff hd).mpr
        simp only [δ,map_sub]
        ring
      exact heq ▸ hm
    have ha := T.sub_mem h₁ (T.mul_mem (T.algebraMap_mem ωK) hb)
    rw [add_sub_cancel_right] at ha
    exact ⟨ha,hb⟩
  obtain ⟨h0,h1⟩ := hpair 0 1 rfl rfl rfl rfl rfl rfl
  obtain ⟨h2,h3⟩ := hpair 2 3 rfl rfl rfl rfl rfl rfl
  obtain ⟨h4,h5⟩ := hpair 4 5 rfl rfl rfl rfl rfl rfl
  let S := (T.restrictScalars ℚ).comap rationalFunctionAlgEmbedding
  have hle : minimumRationalTableField ≤ S := by
    rw [minimum_rational_table_field]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩ | ⟨k,rfl⟩)
    · change j (e i) ∈ T
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    · exact hu k
  exact hle hz

/-- Once a branch has a polynomial inverse in the rational table field,
the §3 cotangent obstruction applies to the actual rational table map. -/
theorem minimum_rational_table_inverse_requires_eleven_coordinates {n : ℕ}
    (inverse : Fin n → MinimumOrdinaryPolynomial)
    (hfield : ∀ i, qinc (inverse i) ∈ minimumRationalTableField)
    (P : Fin 11 → Bool → MvPolynomial (Fin n) ℚ)
    (hfactor : ∀ r k, aeval inverse (P r k) = minimumTestRationalTable r k) : 11 ≤ n := by
  let σ := minimumOrdinarySubstitutionEquiv ωK omega_square_ne
  let g (i : Fin n) := σ.symm (map (Rat.castHom K) (inverse i))
  have hg (i : Fin n) : inc (g i) = j (qinc (inverse i)) := by
    rw [minimum_ordinary_field_embedding_polynomial]
    change kinc (σ (σ.symm _)) = _
    rw [RingEquiv.apply_symm_apply]
  have heval (A : MvPolynomial (Fin n) ℚ) :
      inc (aeval g (map (Rat.castHom K) A)) = j (qinc (aeval inverse A)) := by
    have h : (inc.comp (aeval g)).toRingHom.comp (map (Rat.castHom K)) =
        j.comp (qinc.comp (aeval inverse).toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change inc (aeval g (map (Rat.castHom K) (C c))) = j (qinc (aeval inverse (C c)))
        rw [map_C,aeval_C,aeval_C,rational_cast_hom_eq,inc.commutes]
        rw [qinc.map_rat_algebraMap]
        exact (MinimumRationalTableFieldProof_j_algebraMap c).symm
      · intro i
        change inc (aeval g (map (Rat.castHom K) (X i))) = j (qinc (aeval inverse (X i)))
        rw [map_X,aeval_X,aeval_X,hg]
    exact DFunLike.congr_fun h A
  apply minimum_canonical_inverse_requires_eleven_coordinates f f_injective inc inc_injective g
  · intro i
    rw [hg]
    exact rational_table_mem_eisenstein_table _ (hfield i)
  · intro r
    refine ⟨map (Rat.castHom K) (P r false) + map (Rat.castHom K) (P r true)*C ωK,
      inc_injective ?_⟩
    rw [gcd_row_image,map_add,map_mul,map_add,map_mul,heval,heval,hfactor,hfactor,aeval_C,inc.commutes]

end FourCubes.Minimum

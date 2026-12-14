module

public import FourCubes.MinimumIntersection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.PiLex
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

@[expose] public section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]

/-- Extend vanishing on homogeneous products to the entire ideal square.
The finite decomposition is needed only for members of the origin ideal. -/
theorem component_zero_on_ideal_square
    (I : Ideal A) (project : Γ → A →ₗ[K] A) (degree : Γ)
    (hdecompose : ∀ a ∈ I, ∃ support : Finset Γ,
      (∑ d ∈ support, project d a) = a ∧ ∀ d ∈ support, project d a ∈ I)
    (hwrong : ∀ d e a b, d + e ≠ degree →
      project degree (project d a * project e b) = 0)
    (hmatch : ∀ d e a b, d + e = degree → project d a ∈ I → project e b ∈ I →
      project d a * project e b = 0)
    {x : A} (hx : x ∈ I ^ 2) : project degree x = 0 := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
  intro a ha b hb
  obtain ⟨s, hs, hsa⟩ := hdecompose a ha
  obtain ⟨t, ht, htb⟩ := hdecompose b hb
  calc
    project degree (a*b) =
        ∑ d ∈ s, ∑ e ∈ t, project degree (project d a * project e b) := by
      conv_lhs => rw [← hs, ← ht]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro e he
      by_cases h : d + e = degree
      · rw [hmatch d e a b h (hsa d hd) (htb e he), map_zero]
      · exact hwrong d e a b h

omit [AddMonoid Γ] in
/-- Components annihilating the ideal square separate the corresponding
nonzero homogeneous elements in the ambient quotient. When the elements
lie in the origin ideal this also separates their cotangent classes. -/
theorem independent_classes_of_component_separation {ι : Type*} [Fintype ι]
    (I : Ideal A) (degree : ι → Γ) (project : Γ → A →ₗ[K] A)
    (table : ι → A) (hne : ∀ i, table i ≠ 0)
    (hselect : ∀ i, project (degree i) (table i) = table i)
    (hother : ∀ i j, j ≠ i → project (degree i) (table j) = 0)
    (hvanish : ∀ i x, x ∈ I ^ 2 → project (degree i) x = 0) :
    LinearIndependent K (fun i => (I ^ 2).mkQ (table i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hc i
  let q := (I ^ 2).mkQ.restrictScalars K
  have hq : q (∑ j, coeff j • table j) = 0 := by
    rw [map_sum]
    have hsm (j : ι) : q (coeff j • table j) = coeff j • (I ^ 2).mkQ (table j) :=
      q.map_smul _ _
    simp_rw [hsm]
    exact hc
  have hmem : (∑ j, coeff j • table j) ∈ I ^ 2 :=
    (Submodule.Quotient.mk_eq_zero _).mp hq
  have h := hvanish i _ hmem
  rw [map_sum, Finset.sum_eq_single i] at h
  · rw [map_smul, hselect] at h
    by_contra hci
    have hz := congrArg (fun a : A => (coeff i)⁻¹ • a) h
    rw [smul_smul, inv_mul_cancel₀ hci, one_smul, smul_zero] at hz
    exact hne i hz
  · intro j _ hj
    rw [map_smul, hother i j hj, smul_zero]
  · simp

end GradedSquare

/-- The first six grades track corresponding e and y variables; the
seventh tracks y and Z. -/
def minimumVariableWeight : TestVariable → (Fin 7 → ℕ)
  | .inl j => fun k => if k.val = j.val then 1 else 0
  | .inr (.inl j) => fun k => if k.val = j.val ∨ k.val = 6 then 1 else 0
  | .inr (.inr _) => fun k => if k.val = 6 then 1 else 0

open MvPolynomial

/-- Taking a homogeneous component cannot introduce a constant term. -/
theorem minimum_component_preserves_origin {K : Type*} [Field K]
    (d : Fin 7 → ℕ) (p : MvPolynomial TestVariable K)
    (hp : constantCoeff p = 0) :
    constantCoeff (weightedHomogeneousComponent minimumVariableWeight d p) = 0 := by
  rw [constantCoeff_eq] at *
  simp [coeff_weightedHomogeneousComponent, hp]


/-- A product of two ambient components can contribute only at the sum of
their seven grades. -/
theorem minimum_wrong_degree_product {K : Type*} [Field K]
    (p q : MvPolynomial TestVariable K) (d e target : Fin 7 → ℕ)
    (h : d + e ≠ target) :
    weightedHomogeneousComponent minimumVariableWeight target
      (weightedHomogeneousComponent minimumVariableWeight d p *
        weightedHomogeneousComponent minimumVariableWeight e q) = 0 :=
  ((weightedHomogeneousComponent_isWeightedHomogeneous d p).mul
    (weightedHomogeneousComponent_isWeightedHomogeneous e q)).weightedHomogeneousComponent_ne
      target h.symm


/-- L times the shifted coordinate U, expressed in the original variables. -/
noncomputable def minimumShiftedNumerator {K : Type*} [Field K]
    (ω : K) (k : Fin 3) : MvPolynomial TestVariable K :=
  (∏ j : Fin 6, X (.inl j)) * X (.inr (.inr k)) +
    ∑ j : Fin 6, (∏ l ∈ Finset.univ.erase j, X (.inl l)) *
      (C (basePointCoordinate ω j k) * X (.inr (.inl j)))

theorem minimumShiftedNumerator_image {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) (k : Fin 3) :
    includePoly (minimumShiftedNumerator ω k) =
      (∏ j : Fin 6, includePoly (X (.inl j))) * minimumShiftedCoordinate ω includePoly k := by
  have hC (a : K) : includePoly (C a) = algebraMap K F a := includePoly.commutes a
  simp only [minimumShiftedNumerator, minimumShiftedCoordinate, map_add, map_mul, map_prod,
    map_sum, hC, mul_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hE : includePoly (X (.inl j)) ≠ 0 :=
    (map_ne_zero_iff includePoly hinj).mpr (X_ne_zero _)
  rw [← Finset.prod_erase_mul Finset.univ (fun l : Fin 6 => includePoly (X (.inl l))) hj]
  field_simp


theorem minimumShiftedNumerator_homogeneous {K : Type*} [Field K]
    (ω : K) (k : Fin 3) :
    (minimumShiftedNumerator ω k).IsWeightedHomogeneous minimumVariableWeight
      ((∑ j : Fin 6, minimumVariableWeight (.inl j)) +
        minimumVariableWeight (.inr (.inr k))) := by
  unfold minimumShiftedNumerator
  have hprod (s : Finset (Fin 6)) :
      (∏ j ∈ s, (X (.inl j) : MvPolynomial TestVariable K)).IsWeightedHomogeneous
        minimumVariableWeight (∑ j ∈ s, minimumVariableWeight (.inl j)) :=
    IsWeightedHomogeneous.prod s _ _ fun j _ => isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl j)
  refine ((hprod Finset.univ).mul (isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inr k)))).add ?_
  apply IsWeightedHomogeneous.sum
  intro j hj
  have hgrade : minimumVariableWeight (.inr (.inl j)) =
      minimumVariableWeight (.inl j) + minimumVariableWeight (.inr (.inr k)) := by
    funext l
    by_cases h : l.val = j.val
    · have hl : j.val ≠ 6 := by omega
      simp [minimumVariableWeight, h, hl]
    · simp [minimumVariableWeight, h]
  have hs : (∑ l ∈ Finset.univ.erase j, minimumVariableWeight (.inl l)) +
      minimumVariableWeight (.inr (.inl j)) =
        (∑ l : Fin 6, minimumVariableWeight (.inl l)) + minimumVariableWeight (.inr (.inr k)) := by
    rw [hgrade, ← add_assoc, Finset.sum_erase_add _ _ hj]
  rw [← hs]
  exact (hprod (Finset.univ.erase j)).mul
    ((isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inl j))).C_mul _)

/-- Clearing L gives the same intermediate field, now generated entirely
by images of polynomials. -/
theorem minimum_field_eq_adjoin_numerators {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) :
    IntermediateField.adjoin K
      (Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
        Set.range (minimumShiftedCoordinate ω includePoly)) =
    IntermediateField.adjoin K
      (Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
        Set.range (fun k : Fin 3 => includePoly (minimumShiftedNumerator ω k))) := by
  let E (j : Fin 6) := includePoly (X (.inl j))
  let left := IntermediateField.adjoin K
    (Set.range E ∪ Set.range (minimumShiftedCoordinate ω includePoly))
  let right := IntermediateField.adjoin K
    (Set.range E ∪ Set.range (fun k : Fin 3 => includePoly (minimumShiftedNumerator ω k)))
  have heL (j : Fin 6) : E j ∈ left := IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  have heR (j : Fin 6) : E j ∈ right := IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
  have hL : (∏ j : Fin 6, E j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun j _ => (map_ne_zero_iff includePoly hinj).mpr (X_ne_zero _)
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro x (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact heR j
    · have hmem : includePoly (minimumShiftedNumerator ω k) ∈ right :=
        IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)
      have heq : minimumShiftedCoordinate ω includePoly k =
          includePoly (minimumShiftedNumerator ω k) / ∏ j : Fin 6, E j := by
        apply (eq_div_iff hL).mpr
        rw [mul_comm]
        exact (minimumShiftedNumerator_image ω includePoly hinj k).symm
      rw [heq]
      exact right.div_mem hmem (prod_mem fun j _ => heR j)
  · rintro x (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact heL j
    · change includePoly (minimumShiftedNumerator ω k) ∈ left
      rw [minimumShiftedNumerator_image ω includePoly hinj k]
      exact left.mul_mem (prod_mem fun j _ => heL j)
        (IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩))


/-- The polynomial algebra generated by homogeneous elements contains the
homogeneous components of each of its elements. -/
theorem homogeneous_adjoin_component_mem {K σ Γ : Type*} [Field K] [AddCommMonoid Γ]
    (w : σ → Γ) (generators : Set (MvPolynomial σ K))
    (hgen : ∀ g ∈ generators, ∃ d, g.IsWeightedHomogeneous w d)
    {p : MvPolynomial σ K} (hp : p ∈ Algebra.adjoin K generators) (d : Γ) :
    weightedHomogeneousComponent w d p ∈ Algebra.adjoin K generators := by
  classical
  let S := Algebra.adjoin K generators
  have select {q : MvPolynomial σ K} {e : Γ} (hq : q ∈ S)
      (hh : q.IsWeightedHomogeneous w e) (k : Γ) :
      weightedHomogeneousComponent w k q ∈ S := by
    by_cases h : k = e
    · subst k
      rwa [hh.weightedHomogeneousComponent_same]
    · rw [hh.weightedHomogeneousComponent_ne k h]
      exact S.zero_mem
  have all : ∀ k, weightedHomogeneousComponent w k p ∈ S := by
    induction hp using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨e, he⟩ := hgen g hg
      exact select (Algebra.subset_adjoin hg) he
    | algebraMap r =>
      exact select (S.algebraMap_mem r) (isWeightedHomogeneous_C w r)
    | add a b ha hb ihA ihB =>
      intro k
      rw [map_add]
      exact S.add_mem (ihA k) (ihB k)
    | mul a b ha hb ihA ihB =>
      intro k
      have fa := weightedHomogeneousComponent_finsupp (w := w) (φ := a)
      have fb := weightedHomogeneousComponent_finsupp (w := w) (φ := b)
      have ea := sum_weightedHomogeneousComponent w (φ := a)
      have eb := sum_weightedHomogeneousComponent w (φ := b)
      rw [finsum_eq_sum _ fa] at ea
      rw [finsum_eq_sum _ fb] at eb
      have hexpand : weightedHomogeneousComponent w k (a*b) =
          ∑ i ∈ fa.toFinset, ∑ j ∈ fb.toFinset, weightedHomogeneousComponent w k
            (weightedHomogeneousComponent w i a * weightedHomogeneousComponent w j b) := by
        conv_lhs => rw [← ea, ← eb]
        simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      rw [hexpand]
      exact sum_mem fun i _ => sum_mem fun j _ => select
        (S.mul_mem (ihA i) (ihB j))
        ((weightedHomogeneousComponent_isWeightedHomogeneous i a).mul
          (weightedHomogeneousComponent_isWeightedHomogeneous j b)) k
  exact all d

/-- The polynomial algebra used before taking fractions in Section 3. -/
noncomputable def minimumPolynomialGenerators {K : Type*} [Field K] (ω : K) :
    Set (MvPolynomial TestVariable K) :=
  Set.range (fun j : Fin 6 => X (.inl j)) ∪ Set.range (minimumShiftedNumerator ω)

theorem minimum_generated_component_mem {K : Type*} [Field K] (ω : K)
    {p : MvPolynomial TestVariable K} (hp : p ∈ Algebra.adjoin K (minimumPolynomialGenerators ω))
    (d : Fin 7 → ℕ) :
    weightedHomogeneousComponent minimumVariableWeight d p ∈
      Algebra.adjoin K (minimumPolynomialGenerators ω) := by
  apply homogeneous_adjoin_component_mem _ _ ?_ hp
  rintro g (⟨i, rfl⟩ | ⟨k, rfl⟩)
  · exact ⟨_, isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl i)⟩
  · exact ⟨_, minimumShiftedNumerator_homogeneous ω k⟩


/-- Every member of the actual intersection has a denominator certificate
in the polynomial algebra whose components are already known to stay there. -/
theorem minimum_intersection_fraction_certificate {K F : Type*} [Field K] [Field F]
    [Algebra K F] (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) :
    ∃ a b : MvPolynomial TestVariable K,
      a ∈ Algebra.adjoin K (minimumPolynomialGenerators ω) ∧
      b ∈ Algebra.adjoin K (minimumPolynomialGenerators ω) ∧ b ≠ 0 ∧ p * b = a := by
  let S := Algebra.adjoin K (minimumPolynomialGenerators ω)
  by_cases hzero : p = 0
  · subst p
    exact ⟨0, 1, S.zero_mem, S.one_mem, one_ne_zero, zero_mul _⟩
  have himage : includePoly '' minimumPolynomialGenerators ω =
      Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
        Set.range (fun k : Fin 3 => includePoly (minimumShiftedNumerator ω k)) := by
    ext x
    constructor
    · rintro ⟨y, (⟨j, rfl⟩ | ⟨k, rfl⟩), rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨k, rfl⟩, rfl⟩
  change includePoly p ∈ IntermediateField.adjoin K
    (Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
      Set.range (minimumShiftedCoordinate ω includePoly)) at hp
  rw [minimum_field_eq_adjoin_numerators ω includePoly hinj, ← himage,
    IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_image] at hp
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := hp
  change includePoly p = includePoly a / includePoly b at hab
  have hbne : includePoly b ≠ 0 := by
    intro h
    rw [h, div_zero] at hab
    exact (map_ne_zero_iff includePoly hinj).mpr hzero hab
  refine ⟨a, b, ha, hb, (map_ne_zero_iff includePoly hinj).mp hbne, hinj ?_⟩
  rw [map_mul]
  exact (eq_div_iff hbne).mp hab


/-- If the components of a denominator and a product lie in a subfield,
extract the numerator's components in descending order. At the largest
degree only one pair can contribute, so division recovers that component. -/
theorem components_of_product_left_mem {K F σ Γ : Type*}
    [Field K] [Field F] [Algebra K F] [AddCommMonoid Γ] [LinearOrder Γ]
    (strictAdd : ∀ {a b : Γ}, a < b → ∀ c : Γ, a + c < b + c)
    (w : σ → Γ) (source : MvPolynomial σ K →ₐ[K] F) (S : IntermediateField K F)
    (f g : Γ → MvPolynomial σ K) (hsf : ∀ i, (f i).IsWeightedHomogeneous w i)
    (hsg : ∀ i, (g i).IsWeightedHomogeneous w i)
    (s t : Finset Γ) (top : Γ) (htop : top ∈ t) (hmax : ∀ j ∈ t, j ≤ top)
    (hgTop : source (g top) ≠ 0)
    (hg : ∀ j ∈ t, source (g j) ∈ S)
    (hprod : ∀ d, source (weightedHomogeneousComponent w d
      ((∑ i ∈ s, f i) * (∑ j ∈ t, g j))) ∈ S) :
    ∀ i ∈ s, source (f i) ∈ S := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hm : m ∉ s := fun h => (lt_irrefl m) (hlt m h)
    have expand (d : Γ) : weightedHomogeneousComponent w d
        ((∑ i ∈ insert m s, f i) * (∑ j ∈ t, g j)) =
        weightedHomogeneousComponent w d ((∑ i ∈ s, f i) * (∑ j ∈ t, g j)) +
          ∑ j ∈ t, weightedHomogeneousComponent w d (f m * g j) := by
      rw [Finset.sum_insert hm, add_mul, map_add, Finset.mul_sum, map_sum, add_comm]
    have hsmall : weightedHomogeneousComponent w (m + top)
        ((∑ i ∈ s, f i) * (∑ j ∈ t, g j)) = 0 := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hle : i + j ≤ i + top := by
        rcases (hmax j hj).lt_or_eq with h | rfl
        · simpa only [add_comm i] using (strictAdd h i).le
        · exact le_rfl
      exact ((hsf i).mul (hsg j)).weightedHomogeneousComponent_ne _ (hlt i hi |>
        (fun h => (hle.trans_lt (strictAdd h top)).ne.symm))
    have htopSum : (∑ j ∈ t, weightedHomogeneousComponent w (m + top) (f m * g j)) =
        f m * g top := by
      rw [Finset.sum_eq_single top]
      · exact ((hsf m).mul (hsg top)).weightedHomogeneousComponent_same
      · intro j hj hne
        have hlt := lt_of_le_of_ne (hmax j hj) hne
        apply ((hsf m).mul (hsg j)).weightedHomogeneousComponent_ne
        simpa only [add_comm m] using (strictAdd hlt m).ne.symm
      · exact fun h => (h htop).elim
    have hhit := hprod (m + top)
    rw [expand, hsmall, zero_add, htopSum, map_mul] at hhit
    have hfm : source (f m) ∈ S := by
      have hdiv := S.div_mem hhit (hg top htop)
      rwa [mul_div_cancel_right₀ _ hgTop] at hdiv
    have hrest (d : Γ) : source (weightedHomogeneousComponent w d
        ((∑ i ∈ s, f i) * (∑ j ∈ t, g j))) ∈ S := by
      have hsum : source (∑ j ∈ t, weightedHomogeneousComponent w d (f m * g j)) ∈ S := by
        rw [map_sum]
        apply sum_mem
        intro j hj
        by_cases hd : d = m + j
        · subst d
          rw [((hsf m).mul (hsg j)).weightedHomogeneousComponent_same, map_mul]
          exact S.mul_mem hfm (hg j hj)
        · rw [((hsf m).mul (hsg j)).weightedHomogeneousComponent_ne _ hd, map_zero]
          exact S.zero_mem
      have h := hprod d
      rw [expand, map_add] at h
      simpa only [add_sub_cancel_right] using S.sub_mem h hsum
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hfm
    · exact ih hrest i hi


/-- The actual intersection remains closed under all seven-degree projections. -/
theorem minimum_intersection_component_mem {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) (d : Fin 7 → ℕ) :
    weightedHomogeneousComponent minimumVariableWeight d p ∈ minimumIntersection ω includePoly := by
  classical
  let order : LinearOrder (Fin 7 → ℕ) :=
    LinearOrder.lift' (toLex : (Fin 7 → ℕ) → Lex (Fin 7 → ℕ))
      (toLex : (Fin 7 → ℕ) ≃ Lex (Fin 7 → ℕ)).injective
  letI : LinearOrder (Fin 7 → ℕ) := order
  have hstrict {x y : Fin 7 → ℕ} (h : @LT.lt _ order.toLT x y) (z : Fin 7 → ℕ) :
      @LT.lt _ order.toLT (x + z) (y + z) := by
    change Pi.Lex (· < ·) (· < ·) x y at h
    change Pi.Lex (· < ·) (· < ·) (x+z) (y+z)
    obtain ⟨i, hi, hxy⟩ := h
    exact ⟨i, fun j hj => congrArg (· + z j) (hi j hj), Nat.add_lt_add_right hxy _⟩
  let S := IntermediateField.adjoin K
    (Set.range (fun j : Fin 6 => includePoly (X (.inl j))) ∪
      Set.range (minimumShiftedCoordinate ω includePoly))
  have hsub : Algebra.adjoin K (minimumPolynomialGenerators ω) ≤ S.toSubalgebra.comap includePoly := by
    apply Algebra.adjoin_le
    rintro x (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact minimum_e_mem_intersection ω includePoly j
    · change includePoly (minimumShiftedNumerator ω k) ∈ S
      rw [minimumShiftedNumerator_image ω includePoly hinj k]
      exact S.mul_mem (prod_mem fun j _ => IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
        (IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩))
  obtain ⟨a, b, ha, hb, hbne, hab⟩ := minimum_intersection_fraction_certificate ω includePoly hinj hp
  let f := fun i => weightedHomogeneousComponent minimumVariableWeight i p
  let g := fun i => weightedHomogeneousComponent minimumVariableWeight i b
  have fs : f.HasFiniteSupport := weightedHomogeneousComponent_finsupp p
  have gs : g.HasFiniteSupport := weightedHomogeneousComponent_finsupp b
  have ef : (∑ i ∈ fs.toFinset, f i) = p := by
    have h : (∑ᶠ i, f i) = p := sum_weightedHomogeneousComponent minimumVariableWeight p
    rwa [finsum_eq_sum _ fs] at h
  have eg : (∑ i ∈ gs.toFinset, g i) = b := by
    have h : (∑ᶠ i, g i) = b := sum_weightedHomogeneousComponent minimumVariableWeight b
    rwa [finsum_eq_sum _ gs] at h
  have hgs : gs.toFinset.Nonempty := by
    by_contra h
    exact hbne (by simpa [Finset.not_nonempty_iff_eq_empty.mp h] using eg.symm)
  let top := gs.toFinset.max' hgs
  have hm : top ∈ gs.toFinset := gs.toFinset.max'_mem hgs
  have hmax (i) (hi : i ∈ gs.toFinset) : @LE.le _ order.toLE i top := gs.toFinset.le_max' i hi
  have hgTop : includePoly (g top) ≠ 0 :=
    (map_ne_zero_iff includePoly hinj).mpr (gs.mem_toFinset.mp hm)
  have hmemG (i) (_ : i ∈ gs.toFinset) : includePoly (g i) ∈ S :=
    hsub (minimum_generated_component_mem ω hb i)
  have hprod (i) : includePoly (weightedHomogeneousComponent minimumVariableWeight i
      ((∑ j ∈ fs.toFinset, f j) * (∑ j ∈ gs.toFinset, g j))) ∈ S := by
    rw [ef, eg, hab]
    exact hsub (minimum_generated_component_mem ω ha i)
  change includePoly (f d) ∈ S
  by_cases hd : d ∈ fs.toFinset
  · exact components_of_product_left_mem hstrict minimumVariableWeight includePoly S f g
      (fun i => weightedHomogeneousComponent_isWeightedHomogeneous i p)
      (fun i => weightedHomogeneousComponent_isWeightedHomogeneous i b)
      fs.toFinset gs.toFinset top hm hmax hgTop hmemG hprod d hd
  · have hzero : f d = 0 := by
      by_contra h
      exact hd (fs.mem_toFinset.mpr h)
    rw [hzero, map_zero]
    exact S.zero_mem


private theorem minimumVariableWeight_ne_zero (v : TestVariable) :
    minimumVariableWeight v ≠ 0 := by
  intro h
  rcases v with i | (i | i)
  · have hv := congrFun h ⟨i.val, by omega⟩
    simp [minimumVariableWeight] at hv
  · have hv := congrFun h 6
    simp [minimumVariableWeight] at hv
  · have hv := congrFun h 6
    simp [minimumVariableWeight] at hv

/-- Degree zero in the seven weights contains only constants, so it
vanishes in the origin ideal. -/
theorem minimum_zero_component_at_origin {K : Type*} [Field K]
    (p : MvPolynomial TestVariable K) (hp : constantCoeff p = 0) :
    weightedHomogeneousComponent minimumVariableWeight 0 p = 0 := by
  ext m
  rw [coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero]
  split_ifs with hm <;> try rfl
  have hm0 : m = 0 := by
    ext v
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hv
    have hle := Finsupp.le_weight_of_ne_zero' minimumVariableWeight hv
    rw [hm] at hle
    exact minimumVariableWeight_ne_zero v (le_antisymm hle (fun _ => Nat.zero_le _))
  simpa [hm0, constantCoeff_eq] using hp

private theorem minimum_exceptional_degree_split (i : Fin 6) {d e : Fin 7 → ℕ}
    (hsum : d + e = minimumVariableWeight (.inl i)) : d = 0 ∨ e = 0 := by
  let slot : Fin 7 := ⟨i.val, by omega⟩
  have he (k : Fin 7) : d k + e k = if k.val = i.val then 1 else 0 :=
    congrFun hsum k
  by_cases h : d slot = 0
  · left
    funext k
    by_cases hk : k.val = i.val
    · have heq : k = slot := Fin.ext hk
      simpa [heq] using h
    · have hz := he k
      rw [if_neg hk] at hz
      change d k = 0
      omega
  · right
    funext k
    by_cases hk : k.val = i.val
    · have heq : k = slot := Fin.ext hk
      subst k
      have hz := he slot
      have hs : slot.val = i.val := rfl
      rw [if_pos hs] at hz
      change e slot = 0
      omega
    · have hz := he k
      rw [if_neg hk] at hz
      change e k = 0
      omega


/-- Splitting a line degree forces exactly one factor to have U-degree
one. If neither factor has degree zero, the constant factor has a
positive e-weight. -/
theorem minimum_line_product_degree_split {d e : Fin 7 → ℕ}
    (hU : (d+e) 6 = 1) (hd : d ≠ 0) (he : e ≠ 0) :
    (d 6 = 0 ∧ e 6 = 1 ∧ ∃ k : Fin 6, 0 < d ⟨k.val, by omega⟩) ∨
      (e 6 = 0 ∧ d 6 = 1 ∧ ∃ k : Fin 6, 0 < e ⟨k.val, by omega⟩) := by
  have positive (v : Fin 7 → ℕ) (hv : v ≠ 0) (hzero : v 6 = 0) :
      ∃ k : Fin 6, 0 < v ⟨k.val, by omega⟩ := by
    by_contra h
    apply hv
    funext k
    change v k = 0
    by_cases hk : k.val < 6
    · have hnot : ¬0 < v k := by
        intro hh
        exact h ⟨⟨k.val, hk⟩, hh⟩
      omega
    · have heq : k = 6 := Fin.ext (by omega)
      rwa [heq]
  change d 6 + e 6 = 1 at hU
  by_cases hz : d 6 = 0
  · exact Or.inl ⟨hz, by omega, positive d hd hz⟩
  · exact Or.inr ⟨by omega, by omega, positive e he (by omega)⟩


/-- Restrict to y=0 in the shifted coordinates, or equivalently substitute
Z=U and y=0 in the original polynomial. -/
noncomputable def minimumShiftedSliceMap {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F) :
    MvPolynomial TestVariable K →ₐ[K] F :=
  aeval (Sum.elim (fun j => includePoly (X (.inl j)))
    (Sum.elim (fun _ => 0) (minimumShiftedCoordinate ω includePoly)))

/-- The shifted slice fixes the entire intersection. This follows by
checking the polynomial generators and cancelling a nonzero denominator
in the polynomial fraction certificate. -/
theorem minimum_shifted_slice_fixes_intersection {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) :
    minimumShiftedSliceMap ω includePoly p = includePoly p := by
  let slice := minimumShiftedSliceMap ω includePoly
  have hgen (q : MvPolynomial TestVariable K) (hq : q ∈ minimumPolynomialGenerators ω) :
      slice q = includePoly q := by
    rcases hq with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · simp [slice, minimumShiftedSliceMap]
    · rw [minimumShiftedNumerator_image ω includePoly hinj k]
      simp [slice, minimumShiftedSliceMap, minimumShiftedNumerator]
  have hfix (q : MvPolynomial TestVariable K) (hq : q ∈ Algebra.adjoin K (minimumPolynomialGenerators ω)) :
      slice q = includePoly q := by
    induction hq using Algebra.adjoin_induction with
    | mem q hq => exact hgen q hq
    | algebraMap r => rw [slice.commutes, includePoly.commutes]
    | add a b ha hb ihA ihB => simp only [map_add, ihA, ihB]
    | mul a b ha hb ihA ihB => simp only [map_mul, ihA, ihB]
  obtain ⟨a, b, ha, hb, hbne, hab⟩ := minimum_intersection_fraction_certificate ω includePoly hinj hp
  have hslice := congrArg slice hab
  have horig := congrArg includePoly hab
  simp only [map_mul, hfix a ha, hfix b hb] at hslice
  simp only [map_mul] at horig
  exact mul_right_cancel₀ ((map_ne_zero_iff includePoly hinj).mpr hbne) (hslice.trans horig.symm)


private theorem minimum_weight_at_e (m : TestVariable →₀ ℕ) (i : Fin 6) :
    Finsupp.weight minimumVariableWeight m ⟨i.val, by omega⟩ =
      m (.inl i) + m (.inr (.inl i)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun j (n : ℕ) => n • minimumVariableWeight j) (fun _ => zero_nsmul _)]
  simp only [Finset.sum_apply, nsmul_eq_mul, Fintype.sum_sum_type]
  have hi : i.val ≠ 6 := by omega
  have he (j : Fin 6) : i.val = j.val ↔ i = j := Fin.ext_iff.symm
  simp [minimumVariableWeight, hi, mul_ite, he]

private theorem minimum_weight_at_U (m : TestVariable →₀ ℕ) :
    Finsupp.weight minimumVariableWeight m 6 =
      (∑ i : Fin 6, m (.inr (.inl i))) + ∑ k : Fin 3, m (.inr (.inr k)) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun j (n : ℕ) => n • minimumVariableWeight j) (fun _ => zero_nsmul _)]
  simp only [Finset.sum_apply, nsmul_eq_mul, Fintype.sum_sum_type]
  have hi (i : Fin 6) : 6 ≠ i.val := by omega
  simp [minimumVariableWeight, hi]

/-- A monomial of U-degree one that survives y=0 has exactly one Z factor
and a prescribed common e monomial. -/
theorem minimum_surviving_monomial_shape {m : TestVariable →₀ ℕ} {d : Fin 7 → ℕ}
    (hm : Finsupp.weight minimumVariableWeight m = d) (hU : d 6 = 1)
    (hy : ∀ i : Fin 6, m (.inr (.inl i)) = 0) :
    (∀ i : Fin 6, m (.inl i) = d ⟨i.val, by omega⟩) ∧
      ∃ k : Fin 3, ∀ l : Fin 3, m (.inr (.inr l)) = if l = k then 1 else 0 := by
  constructor
  · intro i
    rw [← hm, minimum_weight_at_e, hy, add_zero]
  · have hz : ∑ k : Fin 3, m (.inr (.inr k)) = 1 := by
      rw [← hm, minimum_weight_at_U] at hU
      simpa [hy] using hU
    let v : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun k => m (.inr (.inr k)))
    have hsum : v.sum (fun _ n => n) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hz
    obtain ⟨k, hk⟩ := (Finsupp.sum_eq_one_iff v).mp hsum
    refine ⟨k, fun l => ?_⟩
    change v l = _
    rw [hk, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl


/-- A homogeneous intersection element of U-degree one has the common e
monomial times a linear form in the three shifted coordinates. -/
theorem minimum_intersection_linear_shape {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) {d : Fin 7 → ℕ}
    (hhom : p.IsWeightedHomogeneous minimumVariableWeight d) (hU : d 6 = 1) :
    ∃ coeff : Fin 3 → K, includePoly p =
      (∏ i : Fin 6, includePoly (X (.inl i)) ^ d ⟨i.val, by omega⟩) *
        ∑ k : Fin 3, algebraMap K F (coeff k) * minimumShiftedCoordinate ω includePoly k := by
  classical
  let E := ∏ i : Fin 6, includePoly (X (.inl i)) ^ d ⟨i.val, by omega⟩
  let basis (k : Fin 3) := E * minimumShiftedCoordinate ω includePoly k
  have hspan : includePoly p ∈ Submodule.span K (Set.range basis) := by
    rw [← minimum_shifted_slice_fixes_intersection ω includePoly hinj hp, p.as_sum, map_sum]
    apply Submodule.sum_mem
    intro m hm
    rw [minimumShiftedSliceMap, aeval_monomial, Finsupp.prod_pow,
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hy : ∀ i : Fin 6, m (.inr (.inl i)) = 0
    · obtain ⟨he, k, hk⟩ := minimum_surviving_monomial_shape
        (hhom (mem_support_iff.mp hm)) hU hy
      simp_rw [he, hy, pow_zero, Finset.prod_const_one, one_mul]
      have hz : (∏ l : Fin 3, minimumShiftedCoordinate ω includePoly l ^
          m (.inr (.inr l))) = minimumShiftedCoordinate ω includePoly k := by
        simp_rw [hk]
        rw [Finset.prod_eq_single k]
        · simp
        · intro l _ hl
          simp [hl]
        · simp
      rw [hz]
      have hb : basis k ∈ Submodule.span K (Set.range basis) :=
        Submodule.subset_span (Set.mem_range_self k)
      simpa only [Algebra.smul_def, basis, E] using Submodule.smul_mem _ (p.coeff m) hb
    · push Not at hy
      obtain ⟨i, hi⟩ := hy
      have hzero : (∏ j : Fin 6, (0 : F) ^ m (.inr (.inl j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hzero, zero_mul, mul_zero, mul_zero]
      exact Submodule.zero_mem _
  obtain ⟨coeff, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan
  refine ⟨coeff, hc.symm.trans ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Algebra.smul_def, basis, E, mul_left_comm]


private theorem minimum_baseLinearValue_eq_sum {K : Type*} [Field K]
    (ω : K) (coeff : Fin 3 → K) (i : Fin 6) :
    minimumBaseLinearValue ω coeff i =
      ∑ k : Fin 3, coeff k * basePointCoordinate ω i k := by
  simp [Fin.sum_univ_succ, minimumBaseLinearValue, basePointCoordinate]
  ring

/-- The original common-denominator numerator is the same linear
combination of the three shifted numerators. -/
theorem minimum_linearNumerator_eq_sum {K : Type*} [Field K]
    (ω : K) (coeff : Fin 3 → K) :
    linearNumerator coeff (minimumBaseLinearValue ω coeff) =
      ∑ k : Fin 3, C (coeff k) * minimumShiftedNumerator ω k := by
  classical
  simp only [linearNumerator, minimumShiftedNumerator, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset (Fin 6)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [minimum_baseLinearValue_eq_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

/-- Connect the actual U-linear shape to the divisibility test for a line
degree. A genuine U-linear factor must vanish when the other factor has a
positive e degree and the product has the weight of the joining line. -/
theorem minimum_line_homogeneous_factor_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (hω : ω^2 + ω + 1 = 0) (hbasis : Function.Injective (eisensteinValue ω))
    (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) {d : Fin 7 → ℕ}
    (hhom : p.IsWeightedHomogeneous minimumVariableWeight d) (hU : d 6 = 1)
    {i j : Fin 6} (hij : i ≠ j) (constantWeight : Fin 6 → ℕ)
    (hweight : ∀ k, constantWeight k + d ⟨k.val, by omega⟩ =
      if k = i ∨ k = j then 0 else 1)
    (hpositive : ∃ k, 0 < constantWeight k) : p = 0 := by
  obtain ⟨coeff, hc⟩ := minimum_intersection_linear_shape ω includePoly hinj hp hhom hU
  let E : MvPolynomial TestVariable K := ∏ k : Fin 6, X (.inl k) ^ d ⟨k.val, by omega⟩
  let L : MvPolynomial TestVariable K := ∏ k : Fin 6, X (.inl k)
  let u : F := ∑ k : Fin 3, algebraMap K F (coeff k) * minimumShiftedCoordinate ω includePoly k
  have hL : includePoly L ≠ 0 := by
    dsimp [L]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => (map_ne_zero_iff includePoly hinj).mpr (X_ne_zero _)
  have hC (k : Fin 3) : includePoly (C (coeff k)) = algebraMap K F (coeff k) := includePoly.commutes _
  have hnum : includePoly (linearNumerator coeff (minimumBaseLinearValue ω coeff)) = u * includePoly L := by
    rw [minimum_linearNumerator_eq_sum, map_sum]
    dsimp [u]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, hC, minimumShiftedNumerator_image ω includePoly hinj k]
    have hLval : includePoly L = ∏ j : Fin 6, includePoly (X (.inl j)) := by
      unfold L
      rw [map_prod]
    rw [← hLval]
    ac_rfl
  have hpval : includePoly p = includePoly E * u := by
    unfold E u
    simp only [map_prod, map_pow]
    exact hc
  have hregular : includePoly p =
      includePoly (E * linearNumerator coeff (minimumBaseLinearValue ω coeff)) / includePoly L := by
    rw [hpval, map_mul, hnum, ← mul_assoc, mul_div_cancel_right₀ _ hL]
  exact line_intersection_linear_factor_zero ω hω hbasis includePoly.toRingHom hinj coeff hij
    constantWeight (fun k => d ⟨k.val, by omega⟩) hweight hpositive p hregular


section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Subtract the value at the origin, then pass to the quotient by the
square of the origin ideal. -/
noncomputable def originLinearPart (origin : A →ₐ[K] K) :
    A →ₗ[K] A ⧸ (RingHom.ker origin.toRingHom) ^ 2 :=
  ((RingHom.ker origin.toRingHom) ^ 2).mkQ.restrictScalars K ∘ₗ
    (LinearMap.id - (Algebra.linearMap K A).comp origin.toLinearMap)

theorem originLinearPart_eq (origin : A →ₐ[K] K) (a : A) :
    originLinearPart origin a =
      ((RingHom.ker origin.toRingHom) ^ 2).mkQ (a - algebraMap K A (origin a)) := rfl

theorem originLinearPart_C (origin : A →ₐ[K] K) (c : K) :
    originLinearPart origin (algebraMap K A c) = 0 := by
  rw [originLinearPart_eq, origin.commutes]
  change ((RingHom.ker origin.toRingHom) ^ 2).mkQ
    (algebraMap K A c - algebraMap K A c) = 0
  rw [sub_self, map_zero]

theorem originLinearPart_mul (origin : A →ₐ[K] K) (a b : A) :
    originLinearPart origin (a*b) =
      origin a • originLinearPart origin b + origin b • originLinearPart origin a := by
  let I := RingHom.ker origin.toRingHom
  let q := (I ^ 2).mkQ.restrictScalars K
  change q _ = _
  simp only [originLinearPart_eq]
  change q (a*b - algebraMap K A (origin (a*b))) =
    origin a • q (b - algebraMap K A (origin b)) +
    origin b • q (a - algebraMap K A (origin a))
  rw [← map_smul, ← map_smul, ← map_add]
  apply sub_eq_zero.mp
  rw [← map_sub]
  have ha : a - algebraMap K A (origin a) ∈ I := by
    change origin (a - algebraMap K A (origin a)) = 0
    rw [map_sub, origin.commutes]
    exact sub_self _
  have hb : b - algebraMap K A (origin b) ∈ I := by
    change origin (b - algebraMap K A (origin b)) = 0
    rw [map_sub, origin.commutes]
    exact sub_self _
  have hprod : (a - algebraMap K A (origin a)) * (b - algebraMap K A (origin b)) ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  convert hprod using 1
  simp only [Algebra.smul_def, map_mul]
  ring

end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly

/-- The actual origin ideal in the intersection ring. -/
noncomputable def minimumOriginIdeal : Ideal R₀ :=
  RingHom.ker (constantCoeff.comp (Subalgebra.val R₀).toRingHom)

/-- Once componentwise closure of the intersection is available, the
ambient finite decomposition restricts to the intersection's origin ideal. -/
theorem minimum_origin_decomposes
    (hclosed : ∀ (d : Fin 7 → ℕ) (p : R₀),
      weightedHomogeneousComponent minimumVariableWeight d (p : MvPolynomial TestVariable K) ∈ R₀)
    (p : R₀) (hp : p ∈ minimumOriginIdeal ω includePoly) :
    ∃ support : Finset (Fin 7 → ℕ),
      (∑ d ∈ support, (⟨weightedHomogeneousComponent minimumVariableWeight d
        (p : MvPolynomial TestVariable K), hclosed d p⟩ : R₀)) = p ∧
      ∀ d ∈ support, (⟨weightedHomogeneousComponent minimumVariableWeight d
        (p : MvPolynomial TestVariable K), hclosed d p⟩ : R₀) ∈ minimumOriginIdeal ω includePoly := by
  classical
  have hfinite := weightedHomogeneousComponent_finsupp
    (w := minimumVariableWeight) (φ := (p : MvPolynomial TestVariable K))
  refine ⟨hfinite.toFinset, ?_, ?_⟩
  · apply Subtype.ext
    have hsum := sum_weightedHomogeneousComponent minimumVariableWeight
      (φ := (p : MvPolynomial TestVariable K))
    rw [finsum_eq_sum _ hfinite] at hsum
    change (Subalgebra.val R₀) (∑ d ∈ hfinite.toFinset,
      (⟨weightedHomogeneousComponent minimumVariableWeight d
        (p : MvPolynomial TestVariable K), hclosed d p⟩ : R₀)) = _
    rw [map_sum]
    exact hsum
  · intro d _
    change constantCoeff (p : MvPolynomial TestVariable K) = 0 at hp
    change constantCoeff (weightedHomogeneousComponent minimumVariableWeight d
      (p : MvPolynomial TestVariable K)) = 0
    exact minimum_component_preserves_origin d (p : MvPolynomial TestVariable K) hp


/-- The actual component projection, now internal to the intersection. -/
noncomputable def minimumIntersectionComponent (hinj : Function.Injective includePoly)
    (d : Fin 7 → ℕ) : R₀ →ₗ[K] R₀ where
  toFun p := ⟨weightedHomogeneousComponent minimumVariableWeight d
    (p : MvPolynomial TestVariable K),
    minimum_intersection_component_mem ω includePoly hinj p.property d⟩
  map_add' p q := Subtype.ext (map_add (weightedHomogeneousComponent minimumVariableWeight d)
    (p : MvPolynomial TestVariable K) (q : MvPolynomial TestVariable K))
  map_smul' c p := Subtype.ext (map_smul (weightedHomogeneousComponent minimumVariableWeight d)
    c (p : MvPolynomial TestVariable K))

theorem minimum_origin_internal_decomposes (hinj : Function.Injective includePoly)
    (p : R₀) (hp : p ∈ minimumOriginIdeal ω includePoly) :
    ∃ support : Finset (Fin 7 → ℕ),
      (∑ d ∈ support, minimumIntersectionComponent ω includePoly hinj d p) = p ∧
      ∀ d ∈ support, minimumIntersectionComponent ω includePoly hinj d p ∈
        minimumOriginIdeal ω includePoly :=
  minimum_origin_decomposes ω includePoly
    (fun d q => minimum_intersection_component_mem ω includePoly hinj q.property d) p hp


/-- None of the six exceptional degrees occurs in the square of the
actual origin ideal of the intersection. -/
theorem minimum_exceptional_component_square_zero (hinj : Function.Injective includePoly)
    (i : Fin 6) {p : R₀} (hp : p ∈ (minimumOriginIdeal ω includePoly) ^ 2) :
    minimumIntersectionComponent ω includePoly hinj (minimumVariableWeight (.inl i)) p = 0 := by
  apply component_zero_on_ideal_square (minimumOriginIdeal ω includePoly)
    (minimumIntersectionComponent ω includePoly hinj) (minimumVariableWeight (.inl i))
    (minimum_origin_internal_decomposes ω includePoly hinj) _ _ hp
  · intro d e a b hne
    apply Subtype.ext
    exact minimum_wrong_degree_product (a : MvPolynomial TestVariable K)
      (b : MvPolynomial TestVariable K) d e _ hne
  · intro d e a b hsum ha hb
    have hzero (q : R₀)
        (hq : minimumIntersectionComponent ω includePoly hinj 0 q ∈
          minimumOriginIdeal ω includePoly) :
        minimumIntersectionComponent ω includePoly hinj 0 q = 0 := by
      apply Subtype.ext
      change weightedHomogeneousComponent minimumVariableWeight 0
        (q : MvPolynomial TestVariable K) = 0
      have hhom := weightedHomogeneousComponent_isWeightedHomogeneous
        (w := minimumVariableWeight) 0 (q : MvPolynomial TestVariable K)
      rw [← hhom.weightedHomogeneousComponent_same]
      exact minimum_zero_component_at_origin _ hq
    rcases minimum_exceptional_degree_split i hsum with rfl | rfl
    · rw [hzero a ha, zero_mul]
    · rw [hzero b hb, mul_zero]


/-- The six exceptional classes are independent in the quotient by the
square of the actual origin ideal. -/
theorem minimum_exceptional_classes_independent (hinj : Function.Injective includePoly) :
    LinearIndependent K (fun i : Fin 6 => ((minimumOriginIdeal ω includePoly) ^ 2).mkQ
      (⟨X (.inl i), minimum_e_mem_intersection ω includePoly i⟩ : R₀)) := by
  let table (i : Fin 6) : R₀ := ⟨X (.inl i), minimum_e_mem_intersection ω includePoly i⟩
  let degree (i : Fin 6) := minimumVariableWeight (.inl i)
  change LinearIndependent K (fun i => ((minimumOriginIdeal ω includePoly) ^ 2).mkQ (table i))
  have hdeg : Function.Injective degree := by
    intro i j h
    have hslot := congrFun h ⟨i.val, by omega⟩
    by_contra hne
    have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
    simp [degree, minimumVariableWeight, hv] at hslot
  apply independent_classes_of_component_separation (minimumOriginIdeal ω includePoly)
    degree (minimumIntersectionComponent ω includePoly hinj) table
  · intro i h
    exact X_ne_zero (R := K) (.inl i : TestVariable) (congrArg Subtype.val h)
  · intro i
    apply Subtype.ext
    exact (isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl i)).weightedHomogeneousComponent_same
  · intro i j hne
    apply Subtype.ext
    exact (isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl j)).weightedHomogeneousComponent_ne
      (degree i) (fun h => hne (hdeg h).symm)
  · intro i _ hp
    exact minimum_exceptional_component_square_zero ω includePoly hinj i hp


def minimumJoiningDegree (i j : Fin 6) (k : Fin 7) : ℕ :=
  if k.val = i.val ∨ k.val = j.val then 0 else 1

/-- The full ideal square has no component at the degree of any joining
line between distinct base points. -/
theorem minimum_line_component_square_zero (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly)
    {i j : Fin 6} (hij : i ≠ j) {p : R₀} (hp : p ∈ (minimumOriginIdeal ω includePoly) ^ 2) :
    minimumIntersectionComponent ω includePoly hinj (minimumJoiningDegree i j) p = 0 := by
  apply component_zero_on_ideal_square (minimumOriginIdeal ω includePoly)
    (minimumIntersectionComponent ω includePoly hinj) (minimumJoiningDegree i j)
    (minimum_origin_internal_decomposes ω includePoly hinj) _ _ hp
  · intro d e a b hne
    apply Subtype.ext
    exact minimum_wrong_degree_product (a : MvPolynomial TestVariable K)
      (b : MvPolynomial TestVariable K) d e _ hne
  · intro d e a b hsum ha hb
    let project := minimumIntersectionComponent ω includePoly hinj
    change project d a * project e b = 0
    have hzero (q : R₀) (hq : project 0 q ∈ minimumOriginIdeal ω includePoly) :
        project 0 q = 0 := by
      apply Subtype.ext
      have hhom := weightedHomogeneousComponent_isWeightedHomogeneous
        (w := minimumVariableWeight) 0 (q : MvPolynomial TestVariable K)
      change weightedHomogeneousComponent minimumVariableWeight 0
        (q : MvPolynomial TestVariable K) = 0
      rw [← hhom.weightedHomogeneousComponent_same]
      exact minimum_zero_component_at_origin _ hq
    by_cases hd : d = 0
    · subst d
      rw [hzero a ha, zero_mul]
    by_cases he : e = 0
    · subst e
      rw [hzero b hb, mul_zero]
    have hU : (d + e) 6 = 1 := by
      have hi : (6 : ℕ) ≠ i.val := by omega
      have hj : (6 : ℕ) ≠ j.val := by omega
      rw [hsum]
      simp [minimumJoiningDegree, hi, hj]
    have hw (k : Fin 6) :
        d ⟨k.val, by omega⟩ + e ⟨k.val, by omega⟩ = if k = i ∨ k = j then 0 else 1 := by
      change (d + e) ⟨k.val, by omega⟩ = _
      rw [hsum]
      have hi : k.val = i.val ↔ k = i := Fin.ext_iff.symm
      have hj : k.val = j.val ↔ k = j := Fin.ext_iff.symm
      simp [minimumJoiningDegree, hi, hj]
    rcases minimum_line_product_degree_split hU hd he with ⟨_, heU, hpos⟩ | ⟨_, hdU, hpos⟩
    · have hlin : project e b = 0 := by
        apply Subtype.ext
        exact minimum_line_homogeneous_factor_zero ω hω hbasis includePoly hinj
          (project e b).property (weightedHomogeneousComponent_isWeightedHomogeneous _ _) heU
          hij (fun k => d ⟨k.val, by omega⟩) hw hpos
      rw [hlin, mul_zero]
    · have hlin : project d a = 0 := by
        apply Subtype.ext
        exact minimum_line_homogeneous_factor_zero ω hω hbasis includePoly hinj
          (project d a).property (weightedHomogeneousComponent_isWeightedHomogeneous _ _) hdU
          hij (fun k => e ⟨k.val, by omega⟩) (fun k => (add_comm _ _).trans (hw k)) hpos
      rw [hlin, zero_mul]


theorem minimumLinePolynomial_homogeneous {K : Type*} [Field K] (ω : K) (i j : Fin 6) :
    (minimumLinePolynomial ω i j).IsWeightedHomogeneous minimumVariableWeight
      (minimumJoiningDegree i j) := by
  let slots := (Finset.univ.erase i).erase j
  have hprod (s : Finset (Fin 6)) :
      (∏ k ∈ s, (X (.inl k) : MvPolynomial TestVariable K)).IsWeightedHomogeneous
        minimumVariableWeight (∑ k ∈ s, minimumVariableWeight (.inl k)) :=
    IsWeightedHomogeneous.prod s _ _ fun k _ =>
      isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl k)
  have hgrade : ∀ i j : Fin 6, ∀ k : Fin 3,
      (∑ l ∈ (Finset.univ.erase i).erase j, minimumVariableWeight (.inl l)) +
        minimumVariableWeight (.inr (.inr k)) = minimumJoiningDegree i j := by decide
  have hgradeY (l : Fin 6) (hl : l ∈ slots) :
      (∑ m ∈ slots.erase l, minimumVariableWeight (.inl m)) +
        minimumVariableWeight (.inr (.inl l)) = minimumJoiningDegree i j := by
    have he : minimumVariableWeight (.inr (.inl l)) =
        minimumVariableWeight (.inl l) + minimumVariableWeight (.inr (.inr 0)) := by
      have h : ∀ l : Fin 6, minimumVariableWeight (.inr (.inl l)) =
          minimumVariableWeight (.inl l) + minimumVariableWeight (.inr (.inr 0)) := by decide
      exact h l
    rw [he, ← add_assoc, Finset.sum_erase_add _ _ hl]
    exact hgrade i j 0
  unfold minimumLinePolynomial
  refine IsWeightedHomogeneous.add ?_ ?_
  · let zDegree := minimumVariableWeight (.inr (.inr 0))
    rw [← hgrade i j 0]
    refine (hprod slots).mul (IsWeightedHomogeneous.sum _ _ zDegree ?_)
    intro k _
    exact (isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inr k))).C_mul _
  · apply IsWeightedHomogeneous.sum
    intro l hl
    rw [← hgradeY l hl]
    exact (hprod (slots.erase l)).mul
      ((isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inr (.inl l))).C_mul _)


/-- The six exceptional functions followed by the five joining lines. -/
noncomputable def minimumCotangentTable (hinj : Function.Injective includePoly) :
    Fin 6 ⊕ Fin 5 → R₀
  | .inl i => ⟨X (.inl i), minimum_e_mem_intersection ω includePoly i⟩
  | .inr l => ⟨_, minimum_table_lines_mem_intersection ω includePoly hinj l⟩

def minimumCotangentDegree : Fin 6 ⊕ Fin 5 → (Fin 7 → ℕ)
  | .inl i => minimumVariableWeight (.inl i)
  | .inr l => minimumJoiningDegree (minimumLinePair l).1 (minimumLinePair l).2

theorem minimum_cotangent_table_homogeneous (hinj : Function.Injective includePoly)
    (l : Fin 6 ⊕ Fin 5) :
    ((minimumCotangentTable ω includePoly hinj l : R₀) : MvPolynomial TestVariable K)
      |>.IsWeightedHomogeneous minimumVariableWeight (minimumCotangentDegree l) := by
  cases l with
  | inl i => exact isWeightedHomogeneous_X (R := K) minimumVariableWeight (.inl i)
  | inr l => exact minimumLinePolynomial_homogeneous ω _ _

/-- Independence of the eleven specified classes modulo the square of the
origin ideal in the actual intersection ring. -/
theorem minimum_eleven_classes_independent (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly) :
    LinearIndependent K (fun l =>
      ((minimumOriginIdeal ω includePoly) ^ 2).mkQ (minimumCotangentTable ω includePoly hinj l)) := by
  have distinct : Function.Injective minimumCotangentDegree := by decide
  have hpair : ∀ l : Fin 5, (minimumLinePair l).1 ≠ (minimumLinePair l).2 := by decide
  apply independent_classes_of_component_separation (minimumOriginIdeal ω includePoly)
    minimumCotangentDegree (minimumIntersectionComponent ω includePoly hinj)
    (minimumCotangentTable ω includePoly hinj)
  · intro l heq
    have h := congrArg (fun a : R₀ => (a : MvPolynomial TestVariable K)) heq
    cases l with
    | inl i => exact X_ne_zero (R := K) (.inl i : TestVariable) h
    | inr l => exact minimumLinePolynomial_ne_zero ω hω hbasis _ _ (hpair l) h
  · intro i
    apply Subtype.ext
    exact (minimum_cotangent_table_homogeneous ω includePoly hinj i).weightedHomogeneousComponent_same
  · intro i j hne
    apply Subtype.ext
    exact (minimum_cotangent_table_homogeneous ω includePoly hinj j).weightedHomogeneousComponent_ne
      (minimumCotangentDegree i) (fun h => hne (distinct h).symm)
  · intro l p hp
    cases l with
    | inl i => exact minimum_exceptional_component_square_zero ω includePoly hinj i hp
    | inr l => exact minimum_line_component_square_zero ω includePoly hω hbasis hinj (hpair l) hp

theorem minimum_cotangent_table_mem_origin (hinj : Function.Injective includePoly)
    (l : Fin 6 ⊕ Fin 5) :
    minimumCotangentTable ω includePoly hinj l ∈ minimumOriginIdeal ω includePoly := by
  have hd : ∀ l, (0 : Fin 7 → ℕ) ≠ minimumCotangentDegree l := by decide
  change constantCoeff _ = 0
  rw [constantCoeff_eq]
  apply (minimum_cotangent_table_homogeneous ω includePoly hinj l).coeff_eq_zero
  simpa using hd l


/-- The concrete parameter count of Section 3. Any polynomial factorization
of the eleven table coordinates through intersection elements uses at least
eleven such elements. -/
theorem minimum_table_requires_eleven_coordinates (hω : ω^2 + ω + 1 = 0)
    (hbasis : Function.Injective (eisensteinValue ω)) (hinj : Function.Injective includePoly)
    {n : ℕ} (inverse : Fin n → R₀)
    (hfactor : ∀ l, ∃ P : MvPolynomial (Fin n) K,
      minimumCotangentTable ω includePoly hinj l = MvPolynomial.aeval inverse P) : 11 ≤ n := by
  let origin : R₀ →ₐ[K] K := (MvPolynomial.aeval (fun _ : TestVariable => (0 : K))).comp
    (Subalgebra.val R₀)
  have horigin (a : R₀) : origin a = constantCoeff (a : MvPolynomial TestVariable K) := by
    exact aeval_zero _
  have hker : RingHom.ker origin.toRingHom = minimumOriginIdeal ω includePoly := by
    ext a
    change origin a = 0 ↔ constantCoeff (a : MvPolynomial TestVariable K) = 0
    rw [horigin]
  let labels := (finSumFinEquiv : Fin 6 ⊕ Fin 5 ≃ Fin 11).symm
  let table := minimumCotangentTable ω includePoly hinj
  have hclasses : LinearIndependent K (fun l => originLinearPart origin (table l)) := by
    have heq : (fun l => originLinearPart origin (table l)) =
        fun l => ((RingHom.ker origin.toRingHom) ^ 2).mkQ (table l) := by
      funext l
      rw [originLinearPart_eq, horigin]
      have hz := minimum_cotangent_table_mem_origin ω includePoly hinj l
      change constantCoeff (table l : MvPolynomial TestVariable K) = 0 at hz
      simp only [hz, map_zero, sub_zero]
    rw [heq]
    have transfer (I : Ideal R₀) (hI : I = minimumOriginIdeal ω includePoly) :
        LinearIndependent K (fun l => (I ^ 2).mkQ (table l)) := by
      subst I
      exact minimum_eleven_classes_independent ω includePoly hω hbasis hinj
    exact transfer _ hker
  exact inverse_coordinate_bound origin (originLinearPart origin) (originLinearPart_C origin)
    (originLinearPart_mul origin) (table ∘ labels) inverse
    (hclasses.comp labels labels.injective) (fun l => hfactor (labels l))

end Intersection
end FourCubes.Minimum

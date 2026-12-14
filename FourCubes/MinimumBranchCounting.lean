module

public import FourCubes.MinimumRootAvoidance

@[expose] public section

namespace FourCubes.Minimum

attribute [local instance 2000] OreLocalization.instAlgebra

open MvPolynomial

/-- A degree-one component with at most ten parameters has a pole in at
least one pulled-back inverse coordinate. Away from its exceptional
denominator, each integral hit satisfies the pole coordinate equation. -/
theorem minimum_degree_one_branch_pole {n : ℕ}
    (a : Fin 11 × Bool → MvPolynomial (Fin n) ℚ) (P : Ideal (MvPolynomial (Fin n) ℚ)) [P.IsPrime]
    (hdom : Ideal.comap (aeval a).toRingHom P = minimumTableIdeal) (hn : n ≤ 10)
    (hdegree : letI := (minimumDominantBranchEmbedding a P hdom).toRingHom.toAlgebra
      Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing P)) = 1) :
    ∃ f : MinimumOrdinaryFunctionField,
      f ∉ Set.range (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField) ∧
      ∃ D : MinimumOrdinaryPolynomial, D ≠ 0 ∧
        ∀ (A B : MvPolynomial TestVariable ℤ), B ≠ 0 →
          algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
              (map (algebraMap ℤ ℚ) A) /
            algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
              (map (algebraMap ℤ ℚ) B) = f →
          ∀ s, D.eval (fun j => (s j : ℚ)) ≠ 0 → minimumComponentHit a P s →
            ∃ u : ℤ, A.eval s = B.eval s * u := by
  obtain ⟨C,D,hCD⟩ := minimum_degree_one_branch_inverse a P hdom hdegree
  let T := MinimumTableCoordinateRing
  let R := MinimumBranchCoordinateRing P
  let q := Ideal.Quotient.mk P
  let t := Ideal.Quotient.mk minimumTableIdeal
  let c := algebraMap T (FractionRing T)
  let j := algebraMap R (FractionRing R)
  let e := minimumTableCoordinateFunctionField
  let emb := minimumDominantBranchEmbedding a P hdom
  let w (i : Fin n) := e (c (t (C i)) / c (t (D i)))
  have hw (i : Fin n) : emb (w i) = j (q (X i)) := by
    have hne : emb (e (c (t (D i)))) ≠ 0 :=
      (map_ne_zero_iff (emb.toRingHom.comp (e.toRingHom.comp c))
        (emb.injective.comp (e.injective.comp (IsFractionRing.injective T _)))).mpr
          (fun h => (hCD i).1 (Ideal.Quotient.eq_zero_iff_mem.mp h))
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hCD i).2
    change q (aeval a (C i) - aeval a (D i)*X i) = 0 at h
    have hm := congrArg j h
    rw [map_zero,map_sub,map_sub,map_mul,map_mul,sub_eq_zero] at hm
    dsimp only [w]
    rw [map_div₀,map_div₀]
    apply (div_eq_iff hne).mpr
    rw [minimum_dominant_branch_embedding_mk a P hdom,
      minimum_dominant_branch_embedding_mk a P hdom,mul_comm]
    exact hm
  have hpole : ∃ i, (w i : MinimumOrdinaryFunctionField) ∉
      Set.range (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField) := by
    by_contra! h
    choose inverse hinverse using h
    exact (by omega : ¬ 11 ≤ n) (minimum_dominant_branch_polynomial_inverse_bound a P hdom inverse
      (fun i => ⟨w i,(hinverse i).symm,hw i⟩))
  obtain ⟨i,hi⟩ := hpole
  have hD : minimumTablePolynomialMap (D i) ≠ 0 := by
    intro hzero
    apply (hCD i).1
    apply (mem_minimum_table_ideal_iff _).mpr
    intro s
    rw [← minimum_table_polynomial_eval,hzero,map_zero]
  have hfrac : (w i : MinimumOrdinaryFunctionField) =
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap (C i)) /
      algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField (minimumTablePolynomialMap (D i)) := by
    change minimumRationalTableField.val (e (c (t (C i))/c (t (D i)))) = _
    rw [map_div₀,map_div₀]
    congr 1
    · exact minimum_table_coordinate_function_field_mk _
    · exact minimum_table_coordinate_function_field_mk _
  refine ⟨w i,hi,minimumTablePolynomialMap (D i),hD,fun A B hB hf s hs hhit => ?_⟩
  obtain ⟨u,hu,hh⟩ := hhit
  have hx := minimum_branch_inverse_cross_at_point a P _ hu (C i) (D i) i (hCD i).2
  rw [show (fun l => (a l).eval (fun j => (u j : ℚ))) = _ from funext hh,
    ← minimum_table_polynomial_eval,← minimum_table_polynomial_eval] at hx
  exact ⟨u i,integral_cross_multiply_of_equal_inverse A B _ _ hB hD (hf.trans hfrac) s (u i) hs hx⟩


/-- A finite family of small components can be simultaneously avoided at a
primitive test value, inside any prescribed base congruence class and
outside any prescribed proper polynomial zero set. -/
theorem minimum_primitive_input_avoids_components_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} (B : Finset ι) (n : ι → ℕ)
    (a : (b : ι) → Fin 11 × Bool → MvPolynomial (Fin (n b)) ℚ)
    (P : (b : ι) → Ideal (MvPolynomial (Fin (n b)) ℚ))
    (hprime : ∀ b ∈ B, (P b).IsPrime)
    (hbase : ∀ b ∈ B, minimumTableIdeal ≤ Ideal.comap (aeval (a b)).toRingHom (P b))
    (hsize : ∀ b ∈ B, n b ≤ 9 ∨ (n b ≤ 10 ∧ ∃ Q ∈ P b, Q ≠ 0))
    (N : ℕ) (hN : N ≠ 0) (D : MinimumOrdinaryPolynomial) (hD : D ≠ 0) :
    ∃ s : TestVariable → ℤ,
      (∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s) ∧
      D.eval (fun j => (s j : ℚ)) ≠ 0 ∧ ∀ b ∈ B, ¬ minimumComponentHit (a b) (P b) s := by
  classical
  let Pole (b : ι) : Prop :=
    ∃ f : MinimumOrdinaryFunctionField,
      f ∉ Set.range (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField) ∧
      ∃ E : MinimumOrdinaryPolynomial, E ≠ 0 ∧
        ∀ (A B : MvPolynomial TestVariable ℤ), B ≠ 0 →
          algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
              (map (algebraMap ℤ ℚ) A) /
            algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField
              (map (algebraMap ℤ ℚ) B) = f →
          ∀ s, E.eval (fun j => (s j : ℚ)) ≠ 0 → minimumComponentHit (a b) (P b) s →
            ∃ u : ℤ, A.eval s = B.eval s*u
  let Closed (b : ι) : Prop :=
    ∃ E : MinimumOrdinaryPolynomial, E ≠ 0 ∧
      ∀ s, minimumComponentHit (a b) (P b) s → E.eval (fun i => (s i : ℚ)) = 0
  let Root (b : ι) : Prop :=
    ∃ (Q : Polynomial MinimumOrdinaryPolynomial) (E : MinimumOrdinaryPolynomial),
      Irreducible (Q.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)) ∧
      1 < Q.natDegree ∧ E ≠ 0 ∧ ∀ s, minimumComponentHit (a b) (P b) s →
        E.eval (fun i => (s i : ℚ)) = 0 ∨ ∃ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z = 0
  have hsplit (b : ι) (hb : b ∈ B) : Pole b ∨ Closed b ∨ Root b := by
    letI := hprime b hb
    have hsmall := hsize b hb
    by_cases hd : Ideal.comap (aeval (a b)).toRingHom (P b) = minimumTableIdeal
    · letI := (minimumDominantBranchEmbedding (a b) (P b) hd).toRingHom.toAlgebra
      letI := minimum_dominant_branch_embedding_finite (a b) (P b) hd hsmall
      let d := Module.finrank minimumRationalTableField (FractionRing (MinimumBranchCoordinateRing (P b)))
      have hpos : 0 < d := Module.finrank_pos
      by_cases hdeg : d = 1
      · exact Or.inl (minimum_degree_one_branch_pole (a b) (P b) hd (by rcases hsmall with h | h <;> omega) hdeg)
      · obtain ⟨Q,E,hQ,hdegree,hE,hroot⟩ := minimum_high_degree_branch_test_obstruction
          (a b) (P b) hd hsmall (show 1 < d by omega)
        refine Or.inr (Or.inr ⟨Q,E,hQ,hdegree,hE,fun s h => ?_⟩)
        by_cases hz : E.eval (fun i => (s i : ℚ)) = 0
        · exact Or.inl hz
        · obtain ⟨t,ht,hhit⟩ := h
          exact Or.inr (hroot _ _ ht hhit hz)
    · obtain ⟨E,hE,hex⟩ := minimum_nondominant_branch_obstruction (a b) (P b)
        (lt_of_le_of_ne (hbase b hb) (Ne.symm hd))
      exact Or.inr (Or.inl ⟨E,hE,fun s ⟨t,ht,hh⟩ => hex (fun i => (t i : ℚ)) s ht hh⟩)
  let C := B.filter Pole
  let L := B.filter (fun b => ¬ Pole b ∧ Closed b)
  let U := B.filter (fun b => ¬ Pole b ∧ ¬ Closed b)
  have hp (b : ι) (h : b ∈ C) : Pole b := (Finset.mem_filter.mp h).2
  have hl (b : ι) (h : b ∈ L) : Closed b := (Finset.mem_filter.mp h).2.2
  have hu (b : ι) (h : b ∈ U) : Root b := by
    obtain ⟨hb,hnp,hnl⟩ := Finset.mem_filter.mp h
    exact ((hsplit b hb).resolve_left hnp).resolve_left hnl
  choose f hf Ec hEc heq using hp
  choose El hEl hClosed using hl
  choose q Eq hq hdeg hEq hRoot using hu
  let poles (b : ι) : MinimumOrdinaryFunctionField := if h : b ∈ C then f b h else 0
  have hpol (b : ι) (hb : b ∈ C) :
      poles b ∉ Set.range (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField) := by
    simpa only [poles,dif_pos hb] using hf b hb
  obtain ⟨num,den,M,r,hM,hNM,hr,hfrac,_,hlocal,hexclude⟩ :=
    minimum_test_pole_progression C poles N hN hpol
  let ep (b : ι) : MinimumOrdinaryPolynomial :=
    if hc : b ∈ C then Ec b hc else if hl : b ∈ L then El b hl else if hu : b ∈ U then Eq b hu else 1
  let Q (b : ι) : Polynomial MinimumOrdinaryPolynomial := if h : b ∈ U then q b h else 0
  have hep (b : ι) : ep b ≠ 0 := by
    unfold ep
    split_ifs with hc hl hu
    exacts [hEc b hc,hEl b hl,hEq b hu,one_ne_zero]
  have hq' (x) (hx : x ∈ U.image Q) :
      Irreducible (x.map (algebraMap MinimumOrdinaryPolynomial MinimumOrdinaryFunctionField)) ∧
        1 < x.natDegree := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    simpa only [Q,dif_pos hb] using And.intro (hq b hb) (hdeg b hb)
  let E := D * ∏ b ∈ B, ep b
  have hE : E ≠ 0 := mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr fun b _ => hep b)
  have hloc : ∀ p : ℕ, p.Prime → ∃ t : TestVariable → ℤ, ∃ j,
      ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval (fun i => r i + (M : ℤ)*t i) := by
    simpa only [affinePolynomialSubstitution_eval] using hlocal
  obtain ⟨s,hs,hsprim,hsE,hroots⟩ := hRoots (U.image Q) hq' r M hM hloc E hE
  have hnone : eval (fun i => (s i : ℚ)) D ≠ 0 ∧
      ∀ b ∈ B, eval (fun i => (s i : ℚ)) (ep b) ≠ 0 := by
    simpa only [E,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] using hsE
  have hres (i : TestVariable) : s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)] :=
    ((hs i).of_dvd (Int.natCast_dvd_natCast.mpr hNM)).trans (hr i)
  refine ⟨s,hres,hsprim,hnone.1,fun b hb hhit => ?_⟩
  have hepb := hnone.2 b hb
  by_cases hbc : b ∈ C
  · have hex : (Ec b hbc).eval (fun i => (s i : ℚ)) ≠ 0 := by
      simpa only [ep,dif_pos hbc] using hepb
    have hshift (i : TestVariable) : ∃ t : ℤ, s i = r i + (M : ℤ)*t :=
      Int.modEq_iff_add_fac.mp (hs i).symm
    choose t ht using hshift
    have hs' : (fun i => r i + (M : ℤ)*t i) = s := (funext ht).symm
    have hmiss := hexclude t b hbc
    rw [hs'] at hmiss
    exact hmiss (heq b hbc _ _ (hfrac b hbc).1
      (by simpa only [poles,dif_pos hbc] using (hfrac b hbc).2) s hex hhit)
  · by_cases hbl : b ∈ L
    · have hne : (El b hbl).eval (fun i => (s i : ℚ)) ≠ 0 := by
        simpa only [ep,dif_neg hbc,dif_pos hbl] using hepb
      exact hne (hClosed b hbl s hhit)
    · have hbu : b ∈ U := by
        have hnp : ¬ Pole b := fun h => hbc (Finset.mem_filter.mpr ⟨hb,h⟩)
        have hnl : ¬ Closed b := fun h => hbl (Finset.mem_filter.mpr ⟨hb,hnp,h⟩)
        exact Finset.mem_filter.mpr ⟨hb,hnp,hnl⟩
      rcases hRoot b hbu s hhit with hz | ⟨z,hz⟩
      · have hne : (Eq b hbu).eval (fun i => (s i : ℚ)) ≠ 0 := by
          simpa only [ep,dif_neg hbc,dif_neg hbl,dif_pos hbu] using hepb
        exact hne hz
      · have hnr := hroots (Q b) (Finset.mem_image_of_mem Q hbu) z
        simp only [Q,dif_pos hbu] at hnr
        exact hnr hz

theorem minimum_primitive_input_avoids_components
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity)
    {ι : Type*} (B : Finset ι) (n : ι → ℕ)
    (a : (b : ι) → Fin 11 × Bool → MvPolynomial (Fin (n b)) ℚ)
    (P : (b : ι) → Ideal (MvPolynomial (Fin (n b)) ℚ))
    (hprime : ∀ b ∈ B, (P b).IsPrime)
    (hbase : ∀ b ∈ B, minimumTableIdeal ≤ Ideal.comap (aeval (a b)).toRingHom (P b))
    (hsize : ∀ b ∈ B, n b ≤ 9 ∨ (n b ≤ 10 ∧ ∃ Q ∈ P b, Q ≠ 0))
    (N : ℕ) (hN : N ≠ 0) (D : MinimumOrdinaryPolynomial) (hD : D ≠ 0) :
    ∃ s : TestVariable → ℤ,
      (∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s) ∧
      D.eval (fun j => (s j : ℚ)) ≠ 0 ∧ ∀ b ∈ B, ¬ minimumComponentHit (a b) (P b) s := by
  exact minimum_primitive_input_avoids_components_of_root_avoidance
    (minimum_primitive_root_avoidance_of_density hHilbert hCoprime)
    B n a P hprime hbase hsize N hN D hD


/-- Avoid a finite family of table maps on their prescribed source equations.
The dimension hypothesis may be witnessed by any nonzero source polynomial. -/
theorem minimum_primitive_input_avoids_table_maps_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (a : (b : ι) → Fin 11 × Bool → MvPolynomial (Fin (n b)) ℚ)
    (J : (b : ι) → Ideal (MvPolynomial (Fin (n b)) ℚ))
    (hsize : ∀ b, n b ≤ 9 ∨ (n b ≤ 10 ∧ ∃ Q ∈ J b, Q ≠ 0))
    (N : ℕ) (hN : N ≠ 0) (D : MinimumOrdinaryPolynomial) (hD : D ≠ 0) :
    ∃ s : TestVariable → ℤ,
      (∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s) ∧
      D.eval (fun j => (s j : ℚ)) ≠ 0 ∧
      ∀ (b : ι) (t : Fin (n b) → ℤ), J b ≤ RingHom.ker (eval (fun i => (t i : ℚ))) →
        ¬ (∀ i : Fin 11 × Bool, (a b i).eval (fun j => (t j : ℚ)) =
          (minimumTestRationalTable i.1 i.2).eval (fun j => (s j : ℚ))) := by
  classical
  letI := Fintype.ofFinite ι
  let K (b : ι) := (minimumBranchIdeal (a b) (J b)).minimalPrimes
  letI (b : ι) : Fintype (K b) := (minimum_branch_components_finite (a b) (J b)).fintype
  let I := Σ b : ι, K b
  let P (b : I) := b.2.val
  have hq (b : I) : minimumBranchIdeal (a b.1) (J b.1) ≤ P b := b.2.property.1.2
  have hprime (b : I) : (P b).IsPrime := b.2.property.1.1
  have hbase (b : I) : minimumTableIdeal ≤ Ideal.comap (aeval (a b.1)).toRingHom (P b) :=
    Ideal.map_le_iff_le_comap.mp (le_sup_left.trans (hq b))
  have hsmall (b : I) : n b.1 ≤ 9 ∨ (n b.1 ≤ 10 ∧ ∃ Q ∈ P b, Q ≠ 0) := by
    rcases hsize b.1 with h | ⟨hn,Q,hQ,hne⟩
    · exact Or.inl h
    · exact Or.inr ⟨hn,Q,(le_sup_right.trans (hq b)) hQ,hne⟩
  obtain ⟨s,hrs,hs,hd,hno⟩ := minimum_primitive_input_avoids_components_of_root_avoidance hRoots
    (Finset.univ : Finset I) (fun b => n b.1) (fun b => a b.1) P
    (fun b _ => hprime b) (fun b _ => hbase b) (fun b _ => hsmall b) N hN D hD
  refine ⟨s,hrs,hs,hd,fun b t ht hh => ?_⟩
  obtain ⟨p,hp,hpt⟩ := minimum_table_hit_lies_on_component (a b) (J b) _ s ht hh
  exact hno ⟨b,⟨p,hp⟩⟩ (Finset.mem_univ _) ⟨t,hpt,hh⟩

theorem minimum_primitive_input_avoids_table_maps
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (a : (b : ι) → Fin 11 × Bool → MvPolynomial (Fin (n b)) ℚ)
    (J : (b : ι) → Ideal (MvPolynomial (Fin (n b)) ℚ))
    (hsize : ∀ b, n b ≤ 9 ∨ (n b ≤ 10 ∧ ∃ Q ∈ J b, Q ≠ 0))
    (N : ℕ) (hN : N ≠ 0) (D : MinimumOrdinaryPolynomial) (hD : D ≠ 0) :
    ∃ s : TestVariable → ℤ,
      (∀ i, s i ≡ minimumOrdinaryBaseInput i [ZMOD (N : ℤ)]) ∧
      minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s) ∧
      D.eval (fun j => (s j : ℚ)) ≠ 0 ∧
      ∀ (b : ι) (t : Fin (n b) → ℤ), J b ≤ RingHom.ker (eval (fun i => (t i : ℚ))) →
        ¬ (∀ i : Fin 11 × Bool, (a b i).eval (fun j => (t j : ℚ)) =
          (minimumTestRationalTable i.1 i.2).eval (fun j => (s j : ℚ))) :=
  minimum_primitive_input_avoids_table_maps_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime) n a J hsize N hN D hD

end FourCubes.Minimum

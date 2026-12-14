module

public import FourCubes.MinimumCoverVariants

@[expose] public section


namespace FourCubes.Minimum

open MvPolynomial

private theorem minimum_affine_substitution_sub_constant {σ : Type*} (P : MvPolynomial σ ℤ)
    (r : σ → ℤ) (M : ℕ) :
    ∃ U : MvPolynomial σ ℤ,
      C (M : ℤ)*U = affinePolynomialSubstitution r (M : ℤ) P - C (P.eval r) := by
  classical
  let f := Int.castRingHom (ZMod M)
  let H := affinePolynomialSubstitution r (M : ℤ) P - C (P.eval r)
  have hmap : (map (σ := σ) f).comp (affinePolynomialSubstitution r (M : ℤ)) =
      (C.comp f).comp (eval r) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [affinePolynomialSubstitution]
    · intro i
      simp [affinePolynomialSubstitution,f]
  have hzero : map f H = 0 := by
    have h := DFunLike.congr_fun hmap P
    change map f (affinePolynomialSubstitution r (M : ℤ) P) = C (f (P.eval r)) at h
    rw [show H = _ from rfl,map_sub,map_C,h,sub_self]
  have hdiv (m : σ →₀ ℕ) : (M : ℤ) ∣ H.coeff m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change f (H.coeff m) = 0
    rw [← coeff_map, hzero, MvPolynomial.coeff_zero] <;> rfl
  choose u hu using hdiv
  refine ⟨∑ m ∈ H.support, monomial m (u m),?_⟩
  change _ = H
  rw [Finset.mul_sum]
  conv_rhs => rw [H.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [C_mul_monomial,← hu m]

/-- A rational polynomial with integral values becomes an integral
polynomial after restricting to any residue class modulo a common
denominator. -/
theorem minimum_integer_valued_polynomial_residue {σ : Type*} (P : MvPolynomial σ ℚ)
    (M : ℕ) (hM : M ≠ 0) (G : MvPolynomial σ ℤ)
    (hG : map (Int.castRingHom ℚ) G = C (M : ℚ)*P)
    (r : σ → ℤ) (a : ℤ) (ha : P.eval (fun i => (r i : ℚ)) = (a : ℚ)) :
    ∃ Q : MvPolynomial σ ℤ,
      map (Int.castRingHom ℚ) Q = affinePolynomialSubstitution (fun i => (r i : ℚ)) (M : ℚ) P := by
  let f := Int.castRingHom ℚ
  let α := affinePolynomialSubstitution (fun i => (r i : ℚ)) (M : ℚ)
  obtain ⟨U,hU⟩ := minimum_affine_substitution_sub_constant G r M
  have hr : (G.eval r : ℚ) = (M : ℚ)*(a : ℚ) := by
    have he := congrArg (eval (fun i => (r i : ℚ))) hG
    rw [map_mul,eval_C,ha,eval_map] at he
    exact (eval₂_comp f r G).trans he
  have hα (c : ℚ) : α (C c) = C c := eval₂Hom_C _ _ _
  have hs : C (M : ℚ)*map f U = C (M : ℚ)*α P - C ((M : ℚ)*(a : ℚ)) := by
    have h := congrArg (map f) hU
    rw [map_mul,map_sub,map_C,map_C,affinePolynomialSubstitution_map,hG] at h
    change C (M : ℚ)*map f U = α (C (M : ℚ)*P) - C (G.eval r : ℚ) at h
    rwa [map_mul,hα,hr] at h
  have hc : (C (M : ℚ) : MvPolynomial σ ℚ) ≠ 0 :=
    fun h => hM (Nat.cast_eq_zero.mp ((C_injective σ ℚ) (h.trans (map_zero C).symm)))
  refine ⟨C a+U,mul_left_cancel₀ hc ?_⟩
  rw [map_add,map_C]
  change C (M : ℚ)*(C (a : ℚ)+map f U) = C (M : ℚ)*α P
  rw [mul_add,hs,← C_mul]
  ring

/-- A common denominator suffices for all four coordinates. -/
private theorem minimum_quadruple_common_denominator {σ : Type*} (q : Quadruple (MvPolynomial σ ℚ)) :
    ∃ (M : ℕ) (G : Quadruple (MvPolynomial σ ℤ)), M ≠ 0 ∧
      G.map (map (Int.castRingHom ℚ)) = q.scale (C (M : ℚ)) := by
  let c : Fin 4 → MvPolynomial σ ℚ := ![q.x,q.y,q.z,q.w]
  choose d hd g hg using fun i => mvPolynomial_clear_denominator (R := ℤ) (c i)
  let D : ℤ := ∏ i, d i
  let M := D.natAbs
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hM : M ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hdiv (i : Fin 4) : d i ∣ (M : ℤ) :=
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).trans Int.dvd_natAbs_self
  choose k hk using hdiv
  let G (i : Fin 4) := C (k i)*g i
  have hG (i : Fin 4) : map (Int.castRingHom ℚ) (G i) = C (M : ℚ)*c i := by
    change map (Int.castRingHom ℚ) (C (k i)*g i) = _
    rw [map_mul,map_C,show map (Int.castRingHom ℚ) (g i) = _ from hg i, ← mul_assoc, ← C_mul]
    congr 2
    change (k i : ℚ)*(d i : ℚ) = (M : ℚ)
    exact_mod_cast (mul_comm (k i) (d i)).trans (hk i).symm
  exact ⟨M,⟨G 0,G 1,G 2,G 3⟩,hM,Quadruple.ext (hG 0) (hG 1) (hG 2) (hG 3)⟩

/-- Each residue class of an integer-valued rational polynomial formula
has an integral polynomial formula with the same parameter count. -/
theorem minimum_integer_valued_quadruple_residue {σ : Type*}
    (q : Quadruple (MvPolynomial σ ℚ)) (hcube : q.cubeSum = 0)
    (hvalues : ∀ t : σ → ℤ, ∃ v : Quadruple ℤ,
      q.map (eval fun i => (t i : ℚ)) = v.map (Int.castRingHom ℚ)) :
    ∃ (M : ℕ) (G : (σ → Fin M) → Quadruple (MvPolynomial σ ℤ)),
      (∀ r, (G r).cubeSum = 0) ∧
      ∀ t : σ → ℤ, ∃ (r : σ → Fin M) (u : σ → ℤ),
        ((G r).map (eval u)).map (Int.castRingHom ℚ) = q.map (eval fun i => (t i : ℚ)) := by
  obtain ⟨M,g,hM,hg⟩ := minimum_quadruple_common_denominator q
  let rZ (r : σ → Fin M) (i : σ) : ℤ := (r i : ℕ)
  let α (r : σ → Fin M) := affinePolynomialSubstitution (fun i => ((r i : ℕ) : ℚ)) (M : ℚ)
  have hG (r : σ → Fin M) : ∃ G : Quadruple (MvPolynomial σ ℤ),
      G.map (map (Int.castRingHom ℚ)) = q.map (α r) := by
    obtain ⟨v,hv⟩ := hvalues (rZ r)
    obtain ⟨x,hx⟩ := minimum_integer_valued_polynomial_residue q.x M hM g.x
      (congrArg Quadruple.x hg) (rZ r) v.x (congrArg Quadruple.x hv)
    obtain ⟨y,hy⟩ := minimum_integer_valued_polynomial_residue q.y M hM g.y
      (congrArg Quadruple.y hg) (rZ r) v.y (congrArg Quadruple.y hv)
    obtain ⟨z,hz⟩ := minimum_integer_valued_polynomial_residue q.z M hM g.z
      (congrArg Quadruple.z hg) (rZ r) v.z (congrArg Quadruple.z hv)
    obtain ⟨w,hw⟩ := minimum_integer_valued_polynomial_residue q.w M hM g.w
      (congrArg Quadruple.w hg) (rZ r) v.w (congrArg Quadruple.w hv)
    exact ⟨⟨x,y,z,w⟩,Quadruple.ext hx hy hz hw⟩
  choose G hG using hG
  refine ⟨M,G,fun r => ?_,fun t => ?_⟩
  · apply MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    rw [map_zero,← Quadruple.cubeSum_map,hG,Quadruple.cubeSum_map,hcube,map_zero]
  · have hM₀ : 0 < (M : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hM
    let r (i : σ) : Fin M := ⟨(t i % (M : ℤ)).toNat, (Int.toNat_lt
      (Int.emod_nonneg _ hM₀.ne.symm)).mpr (Int.emod_lt_of_pos _ hM₀)⟩
    let u (i : σ) : ℤ := t i / (M : ℤ)
    have htu (i : σ) : (r i : ℕ) + (M : ℤ)*u i = t i := by
      change ((t i % (M : ℤ)).toNat : ℤ) + (M : ℤ)*(t i / (M : ℤ)) = t i
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hM₀.ne.symm),Int.emod_add_mul_ediv]
    have htuQ : (fun i => ((r i : ℕ) : ℚ) + (M : ℚ)*(u i : ℚ)) = fun i => (t i : ℚ) := by
      funext i
      exact_mod_cast htu i
    refine ⟨r,u,?_⟩
    rw [← minimum_eval_cast_quadruple,hG]
    apply Quadruple.ext <;> simp only [Quadruple.map,α,affinePolynomialSubstitution_eval,htuQ]

private theorem minimum_cast_quadruple_injective :
    Function.Injective (Quadruple.map (Int.castRingHom ℚ)) := by
  intro q v h
  exact Quadruple.ext
    (Int.cast_injective (congrArg Quadruple.x h))
    (Int.cast_injective (congrArg Quadruple.y h))
    (Int.cast_injective (congrArg Quadruple.z h))
    (Int.cast_injective (congrArg Quadruple.w h))

/-- The primitive lower bound for integer-valued rational polynomial
covers, with permutation of the output allowed. -/
theorem minimum_primitive_integer_valued_cover_parameters_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℚ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval fun i => (t i : ℚ))).cubeSum = 0)
    (hvalues : ∀ (b : ι) (t : Fin (n b) → ℤ), ∃ v : Quadruple ℤ,
      (f b).map (eval fun i => (t i : ℚ)) = v.map (Int.castRingHom ℚ))
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 → q.content = 1 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval fun i => (t i : ℚ))) =
          q.map (Int.castRingHom ℚ)) :
    ∃ b : ι, 10 ≤ n b := by
  classical
  choose M G hG hres using fun b => minimum_integer_valued_quadruple_residue (f b)
    (minimum_rational_cubeSum_identity (f b) (hf b)) (hvalues b)
  let I := Σ b : ι, Fin (n b) → Fin (M b)
  obtain ⟨b,hb⟩ := minimum_primitive_permuted_integer_cover_parameters_of_root_avoidance hRoots
    (fun b : I => n b.1) (fun b => G b.1 b.2) (fun b t => by rw [Quadruple.cubeSum_map,hG,map_zero]) (by
      intro q hq hp
      obtain ⟨b,t,π,hh⟩ := hcover q hq hp
      obtain ⟨r,u,hr⟩ := hres b t
      refine ⟨⟨b,r⟩,u,π,minimum_cast_quadruple_injective ?_⟩
      rw [minimum_permute_quadruple_map,hr,hh])
  exact ⟨b.1,hb⟩

theorem minimum_primitive_integer_valued_cover_parameters
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℚ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval fun i => (t i : ℚ))).cubeSum = 0)
    (hvalues : ∀ (b : ι) (t : Fin (n b) → ℤ), ∃ v : Quadruple ℤ,
      (f b).map (eval fun i => (t i : ℚ)) = v.map (Int.castRingHom ℚ))
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 → q.content = 1 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval fun i => (t i : ℚ))) =
          q.map (Int.castRingHom ℚ)) :
    ∃ b : ι, 10 ≤ n b :=
  minimum_primitive_integer_valued_cover_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime) n f hf hvalues hcover

/-- The all-integer lower bound for integer-valued rational polynomial
covers, with permutation of the output allowed. -/
theorem minimum_all_integer_valued_cover_parameters_of_root_avoidance
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℚ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval fun i => (t i : ℚ))).cubeSum = 0)
    (hvalues : ∀ (b : ι) (t : Fin (n b) → ℤ), ∃ v : Quadruple ℤ,
      (f b).map (eval fun i => (t i : ℚ)) = v.map (Int.castRingHom ℚ))
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval fun i => (t i : ℚ))) =
          q.map (Int.castRingHom ℚ)) :
    ∃ b : ι, 11 ≤ n b := by
  classical
  choose M G hG hres using fun b => minimum_integer_valued_quadruple_residue (f b)
    (minimum_rational_cubeSum_identity (f b) (hf b)) (hvalues b)
  let I := Σ b : ι, Fin (n b) → Fin (M b)
  obtain ⟨b,hb⟩ := minimum_all_permuted_integer_cover_parameters_of_root_avoidance hRoots
    (fun b : I => n b.1) (fun b => G b.1 b.2) (fun b t => by rw [Quadruple.cubeSum_map,hG,map_zero]) (by
      intro q hq
      obtain ⟨b,t,π,hh⟩ := hcover q hq
      obtain ⟨r,u,hr⟩ := hres b t
      refine ⟨⟨b,r⟩,u,π,minimum_cast_quadruple_injective ?_⟩
      rw [minimum_permute_quadruple_map,hr,hh])
  exact ⟨b.1,hb⟩

theorem minimum_all_integer_valued_cover_parameters
    (hHilbert : MinimumHilbertRootDensity) (hCoprime : MinimumCoprimeValueDensity)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℚ))
    (hf : ∀ (b : ι) (t : Fin (n b) → ℤ), ((f b).map (eval fun i => (t i : ℚ))).cubeSum = 0)
    (hvalues : ∀ (b : ι) (t : Fin (n b) → ℤ), ∃ v : Quadruple ℤ,
      (f b).map (eval fun i => (t i : ℚ)) = v.map (Int.castRingHom ℚ))
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      ∃ (b : ι) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        minimumPermuteQuadruple π ((f b).map (eval fun i => (t i : ℚ))) =
          q.map (Int.castRingHom ℚ)) :
    ∃ b : ι, 11 ≤ n b :=
  minimum_all_integer_valued_cover_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime) n f hf hvalues hcover

end FourCubes.Minimum

import FourCubes.MinimumTestFamily


namespace FourCubes.Minimum

open MvPolynomial

private abbrev E := Eisenstein.IntegerRing

private def coordinates {R : Type*} (q : Quadruple R) : Fin 4 → R :=
  ![q.x,q.y,q.z,q.w]

private def rowOrder (r : Fin 11) : Fin 4 → Fin 4 :=
  let row := minimumGcdRow r
  ![row.leftFirst,row.leftSecond,row.rightFirst,row.rightSecond]

private theorem rowOrder_bijective : ∀ r : Fin 11, Function.Bijective (rowOrder r) := by
  decide

/-- Specialize the polynomial gcd of a selected row in any four-cube map. -/
noncomputable def minimumSelectedGcd {σ : Type*} (q : Quadruple (MvPolynomial σ E))
    (r : Fin 11) : MvPolynomial σ E :=
  let p := minimumSelectPair (C (QuadraticAlgebra.omega : E)) (minimumGcdRow r) q
  polynomialPairGcd p.1 p.2

private noncomputable def numericalRowGcd (r : Fin 11) (q : Quadruple E) : E :=
  let p := minimumSelectPair (QuadraticAlgebra.omega : E) (minimumGcdRow r) q
  integralPairGcd p.1 p.2

/-- A primitive quadruple over the Eisenstein integers. Integer Bézout
certificates also give this property after embedding the integers. -/
def MinimumTestPrimitive (q : Quadruple E) : Prop :=
  ∀ d : E, d ∣ q.x → d ∣ q.y → d ∣ q.z → d ∣ q.w → d ∣ 1

private theorem sum_four {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ]
  abel

private theorem row_selected_gcd_specializes {σ : Type*}
    (q : Quadruple (MvPolynomial σ E)) (hq : q.cubeSum = 0)
    (s : σ → E) (hs : MinimumTestPrimitive (q.map (eval s))) (r : Fin 11)
    (hrow : let p := minimumSelectPair (C (QuadraticAlgebra.omega : E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ∃ d ∈ integralEisensteinCorrections,
      numericalRowGcd r (q.map (eval s)) = d * (minimumSelectedGcd q r).eval s := by
  let x := coordinates q (rowOrder r 0)
  let y := coordinates q (rowOrder r 1)
  let z := coordinates q (rowOrder r 2)
  let w := coordinates q (rowOrder r 3)
  have hsum : x^3+y^3+z^3+w^3 = 0 := by
    have he : (∑ i : Fin 4, (coordinates q (rowOrder r i))^3) =
        ∑ i : Fin 4, (coordinates q i)^3 :=
      Equiv.sum_comp (Equiv.ofBijective _ (rowOrder_bijective r)) (fun i => (coordinates q i)^3)
    exact (sum_four (fun i => (coordinates q (rowOrder r i))^3)).symm.trans
      (he.trans ((sum_four (fun i => (coordinates q i)^3)).trans hq))
  have hprim d (hx : d ∣ x.eval s) (hy : d ∣ y.eval s) (hz : d ∣ z.eval s) (hw : d ∣ w.eval s) :
      d ∣ 1 := by
    have h (i : Fin 4) : d ∣ (coordinates q (rowOrder r i)).eval s := by
      fin_cases i <;> assumption
    have hall (i : Fin 4) : d ∣ (coordinates q i).eval s := by
      obtain ⟨j, rfl⟩ := (rowOrder_bijective r).2 i
      exact h j
    exact hs d (hall 0) (hall 1) (hall 2) (hall 3)
  have he (k : Fin 3) : pairRoot (C (QuadraticAlgebra.omega : E) : MvPolynomial σ E) k =
      C (pairRoot (QuadraticAlgebra.omega : E) k) := by simp [pairRoot]
  have hrow' : x + C (pairRoot QuadraticAlgebra.omega (minimumGcdRow r).leftRoot)*y ≠ 0 ∨
      z + C (pairRoot QuadraticAlgebra.omega (minimumGcdRow r).rightRoot)*w ≠ 0 := by
    simpa [minimumSelectPair, he, x, y, z, w, coordinates, rowOrder] using hrow
  have h := polynomial_pair_gcd_specializes x y z w hsum
    (minimumGcdRow r).leftRoot (minimumGcdRow r).rightRoot s hprim hrow'
  have hcoord (i : Fin 4) : (coordinates q i).eval s = coordinates (q.map (eval s)) i := by
    fin_cases i <;> rfl
  rw [show x.eval s = coordinates (q.map (eval s)) (rowOrder r 0) from hcoord _,
    show y.eval s = coordinates (q.map (eval s)) (rowOrder r 1) from hcoord _,
    show z.eval s = coordinates (q.map (eval s)) (rowOrder r 2) from hcoord _,
    show w.eval s = coordinates (q.map (eval s)) (rowOrder r 3) from hcoord _] at h
  simpa [x, y, z, w, numericalRowGcd, minimumSelectedGcd, minimumSelectPair,
    coordinates, rowOrder, he] using h

private theorem correction_ne_zero (d : E) (hd : d ∈ integralEisensteinCorrections) : d ≠ 0 := by
  unfold integralEisensteinCorrections at hd
  obtain ⟨⟨k,a,b⟩, hm, rfl⟩ := Finset.mem_image.mp hd
  have hab := List.mem_toFinset.mp (Finset.mem_product.mp hm).2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  have hunit : (⟨a,b⟩ : E) ≠ 0 := by
    rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  exact mul_ne_zero (pow_ne_zero _ (by decide)) hunit

private abbrev K := FractionRing E

private noncomputable def toK : E →+* K := algebraMap _ _

private noncomputable def correctionsK : Finset K := integralEisensteinCorrections.image toK

private theorem correctionsK_ne_zero (a : K) (ha : a ∈ correctionsK) : a ≠ 0 := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  exact (map_ne_zero_iff toK (IsFractionRing.injective _ _)).mpr (correction_ne_zero d hd)

private theorem eval_mapped {σ : Type*} (s : σ → E) (f : MvPolynomial σ E) :
    (map toK f).eval (toK ∘ s) = toK (f.eval s) := by
  rw [eval_map]
  simpa only [eval, coe_eval₂Hom, RingHom.comp_id] using (eval₂_comp_left toK (RingHom.id E) s f).symm

/-- For each fixed polynomial four-cube map, a finite family of row
polynomials recovers the eleven evaluated test gcds at every primitive hit.
The row polynomials here use the gcd normalization of the integral ring. -/
theorem finite_minimum_cover_gcd_family {σ : Type*}
    (q : Quadruple (MvPolynomial σ E)) (hq : q.cubeSum = 0)
    (hrows : ∀ r : Fin 11, let p := minimumSelectPair (C (QuadraticAlgebra.omega : E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ∃ family : Finset (Fin 11 → MvPolynomial σ K),
      ∀ (t : σ → E) (s : TestVariable → E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (q.map (eval t) = minimumTestH.map (eval s) ∨
          q.map (eval t) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r, (P r).eval (toK ∘ t) =
          toK ((minimumSelectedGcd minimumTestH r).eval s) := by
  classical
  let ratios := (correctionsK ×ˢ correctionsK).image fun p => p.2/p.1
  obtain ⟨family, hfamily⟩ := finite_row_rescaled_polynomial_family
    (fun r => map toK (minimumSelectedGcd q r)) (fun _ => ratios)
  refine ⟨family, fun t s hs hh => hfamily (toK ∘ t)
    (fun r => toK ((minimumSelectedGcd minimumTestH r).eval s)) (fun r => ?_)⟩
  rw [eval_mapped]
  have hp : MinimumTestPrimitive (q.map (eval t)) := by
    rcases hh with h | h
    · exact h.symm ▸ hs
    · rw [h]
      intro d hx hy hz hw
      exact hs d (by simpa [Quadruple.scale] using hx) (by simpa [Quadruple.scale] using hy)
        (by simpa [Quadruple.scale] using hz) (by simpa [Quadruple.scale] using hw)
  obtain ⟨a, ha, hA⟩ := row_selected_gcd_specializes minimumTestH minimumTestH_cubeSum s hs r
    (Or.inl (minimum_test_selected_first_ne_zero r))
  obtain ⟨b, hb, hB⟩ := row_selected_gcd_specializes q hq t hp r (hrows r)
  let N := numericalRowGcd r (q.map (eval t))
  have hhit : ∃ a' ∈ integralEisensteinCorrections, N = a' * (minimumSelectedGcd minimumTestH r).eval s := by
    rcases hh with h | h
    · exact ⟨a, ha, by simpa only [N, h] using hA⟩
    · unfold N numericalRowGcd
      rw [h, minimumSelectPair_scale]
      simpa only [neg_mul, one_mul, Prod.fst, Prod.snd] using integral_pair_correction_neg_target ha hA
  obtain ⟨a', ha', hA'⟩ := hhit
  exact finite_gcd_correction_ratios correctionsK correctionsK
    (common := toK N)
    ⟨toK a', Finset.mem_image_of_mem _ ha', by rw [hA', map_mul]⟩
    ⟨toK b, Finset.mem_image_of_mem _ hb, correctionsK_ne_zero _ (Finset.mem_image_of_mem _ hb),
      by rw [show N = _ from hB, map_mul]⟩ correctionsK_ne_zero

/-- Rational coordinates in the basis 1, ω. -/
abbrev MinimumRationalEisenstein := QuadraticAlgebra ℚ (-1) (-1)

instance minimumRationalEisenstein_no_root : Fact (∀ r : ℚ, r^2 ≠ -1+(-1)*r) :=
  ⟨fun r h => by nlinarith [sq_nonneg (r+1/2)]⟩

private def fromIntegral : E →+* MinimumRationalEisenstein where
  toFun x := ⟨(x.re : ℚ), (x.im : ℚ)⟩
  map_zero' := by ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change ((1 : ℤ) : ℚ) = 1
      simp
    · change ((0 : ℤ) : ℚ) = 0
      simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private theorem fromIntegral_injective : Function.Injective fromIntegral := by
  intro a b h
  apply QuadraticAlgebra.ext
  · exact Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.re h)
  · exact Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.im h)

/-- The canonical embedding of the fraction field into the model with
explicit rational coefficients. -/
noncomputable def minimumRationalEmbedding : FractionRing E →+* MinimumRationalEisenstein :=
  IsFractionRing.lift fromIntegral_injective

theorem minimumRationalEmbedding_integral (a : E) :
    minimumRationalEmbedding (algebraMap E (FractionRing E) a) =
      ⟨(a.re : ℚ), (a.im : ℚ)⟩ :=
  IsFractionRing.lift_algebraMap fromIntegral_injective a

def rationalCoordinate : Bool → MinimumRationalEisenstein →ₗ[ℚ] ℚ
  | false => ⟨⟨QuadraticAlgebra.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | true => ⟨⟨QuadraticAlgebra.im, fun _ _ => rfl⟩, fun _ _ => rfl⟩

noncomputable def coordinatePolynomial {σ : Type*} (k : Bool)
    (f : MvPolynomial σ MinimumRationalEisenstein) : MvPolynomial σ ℚ :=
  ∑ m ∈ f.support, monomial m (rationalCoordinate k (f.coeff m))

theorem coordinatePolynomial_eval {σ : Type*} (k : Bool)
    (f : MvPolynomial σ MinimumRationalEisenstein) (t : σ → ℚ) :
    (coordinatePolynomial k f).eval t =
      rationalCoordinate k (f.eval (fun i => algebraMap ℚ MinimumRationalEisenstein (t i))) := by
  classical
  unfold coordinatePolynomial
  have he := eval₂_eq (RingHom.id MinimumRationalEisenstein)
    (fun i => algebraMap ℚ MinimumRationalEisenstein (t i)) f
  change f.eval (fun i => algebraMap ℚ MinimumRationalEisenstein (t i)) = _ at he
  rw [map_sum, he, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [eval_monomial, RingHom.id_apply, Finsupp.prod, ← map_pow, ← map_prod]
  change rationalCoordinate k (f.coeff m) * (∏ i ∈ m.support, t i ^ m i) =
    rationalCoordinate k (f.coeff m * algebraMap ℚ MinimumRationalEisenstein
      (∏ i ∈ m.support, t i ^ m i))
  rw [mul_comm (f.coeff m), ← Algebra.smul_def, map_smul]
  exact mul_comm _ _

/-- The finite family of §5.1 can be expressed by 22 rational polynomials
when the covering-map parameters are ordinary integers. -/
theorem finite_minimum_cover_rational_gcd_family {σ : Type*}
    (q : Quadruple (MvPolynomial σ E)) (hq : q.cubeSum = 0)
    (hrows : ∀ r : Fin 11, let p := minimumSelectPair (C (QuadraticAlgebra.omega : E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (q.map (eval fun i => (t i : E)) = minimumTestH.map (eval s) ∨
          q.map (eval fun i => (t i : E)) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r k, (P r k).eval (fun i => (t i : ℚ)) =
          rationalCoordinate k (fromIntegral ((minimumSelectedGcd minimumTestH r).eval s)) := by
  classical
  obtain ⟨family, hf⟩ := finite_minimum_cover_gcd_family q hq hrows
  let unfoldCoords (P : Fin 11 → MvPolynomial σ K) (r : Fin 11) (k : Bool) :=
    coordinatePolynomial k (map minimumRationalEmbedding (P r))
  refine ⟨family.image unfoldCoords, fun t s hs hh => ?_⟩
  obtain ⟨P, hP, hvalue⟩ := hf (fun i => (t i : E)) s hs hh
  refine ⟨unfoldCoords P, Finset.mem_image_of_mem _ hP, fun r k => ?_⟩
  rw [show unfoldCoords P r k = coordinatePolynomial k (map minimumRationalEmbedding (P r)) from rfl,
    coordinatePolynomial_eval, eval_map]
  have he (a : E) : minimumRationalEmbedding (toK a) = fromIntegral a :=
    IsFractionRing.lift_algebraMap fromIntegral_injective a
  have hpoint : (fun i => algebraMap ℚ MinimumRationalEisenstein (t i : ℚ)) =
      minimumRationalEmbedding ∘ toK ∘ fun i => (t i : E) := by
    funext i
    simp only [Function.comp_apply, map_intCast]
  have hcompose := (eval₂_comp_left minimumRationalEmbedding (RingHom.id K)
    (toK ∘ fun i => (t i : E)) (P r)).symm
  simp only [RingHom.comp_id] at hcompose
  rw [hpoint, hcompose]
  change rationalCoordinate k (minimumRationalEmbedding ((P r).eval (toK ∘ fun i => (t i : E)))) = _
  rw [hvalue, he]

/-- For an arbitrary cubic map, the nonzero test rows exclude any
identically zero row of the covering map. -/
theorem finite_minimum_cover_rational_gcd_family_on_open {σ : Type*}
    (q : Quadruple (MvPolynomial σ E)) (hq : q.cubeSum = 0) :
    ∃ family : Finset (Fin 11 → Bool → MvPolynomial σ ℚ),
      ∀ (t : σ → ℤ) (s : TestVariable → E),
        MinimumTestPrimitive (minimumTestH.map (eval s)) →
        (∀ r : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow r)
          (minimumTestH.map (eval s))).1 ≠ 0) →
        (q.map (eval fun i => (t i : E)) = minimumTestH.map (eval s) ∨
          q.map (eval fun i => (t i : E)) = (minimumTestH.map (eval s)).scale (-1)) →
        ∃ P ∈ family, ∀ r k, (P r k).eval (fun i => (t i : ℚ)) =
          rationalCoordinate k (fromIntegral ((minimumSelectedGcd minimumTestH r).eval s)) := by
  classical
  by_cases hrows : ∀ r : Fin 11,
      let p := minimumSelectPair (C (QuadraticAlgebra.omega : E)) (minimumGcdRow r) q
      p.1 ≠ 0 ∨ p.2 ≠ 0
  · obtain ⟨family, hf⟩ := finite_minimum_cover_rational_gcd_family q hq hrows
    exact ⟨family, fun t s hs _ hh => hf t s hs hh⟩
  · refine ⟨∅, fun t s _ hopen hh => ?_⟩
    obtain ⟨r, hr⟩ := not_forall.mp hrows
    let ev := eval (fun i => (t i : E))
    have hz : (minimumSelectPair (C (QuadraticAlgebra.omega : E)) (minimumGcdRow r) q).1 = 0 :=
      not_ne_iff.mp fun h => hr (Or.inl h)
    have he : ev (C (QuadraticAlgebra.omega : E)) = QuadraticAlgebra.omega := eval_C _
    have heval := congrArg Prod.fst (minimumSelectPair_map ev (C (QuadraticAlgebra.omega : E))
      (minimumGcdRow r) q)
    dsimp only at heval
    rw [hz, map_zero, he] at heval
    exfalso
    rcases hh with h | h
    · exact hopen r (h ▸ heval.symm)
    · rw [h, minimumSelectPair_scale] at heval
      exact hopen r (by simpa using heval.symm)

end FourCubes.Minimum

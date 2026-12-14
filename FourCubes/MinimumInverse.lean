module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

/-! The integral-preimage obstruction in Section 4, once the residue
witnesses at the poles have been constructed. -/
namespace FourCubes.Minimum

/-- A reduced denominator that vanishes modulo the witness prime
cannot divide a numerator that is nonzero there. -/
theorem no_integral_coordinate_at_pole {q numerator denominator : ℤ}
    (hd : q ∣ denominator) (hn : ¬ q ∣ numerator) :
    ¬ ∃ t : ℤ, numerator = denominator * t := by
  rintro ⟨t, rfl⟩
  exact hn (dvd_mul_of_dvd_left hd t)

/-- Each prescribed residue excludes its own branch. The last conclusion
keeps a target coordinate nonzero modulo that branch's witness modulus. -/
theorem exclude_pole_branches {ι : Type*}
    (q num den target numAtResidue denAtResidue targetAtResidue : ι → ℤ)
    (hn : ∀ i, num i ≡ numAtResidue i [ZMOD q i])
    (hd : ∀ i, den i ≡ denAtResidue i [ZMOD q i])
    (ht : ∀ i, target i ≡ targetAtResidue i [ZMOD q i])
    (hnum : ∀ i, ¬ q i ∣ numAtResidue i)
    (hden : ∀ i, q i ∣ denAtResidue i)
    (htarget : ∀ i, ¬ q i ∣ targetAtResidue i) :
    (¬ ∃ i t, num i = den i * t) ∧ ∀ i, ¬ q i ∣ target i := by
  constructor
  · rintro ⟨i, t, heq⟩
    have hdiv : q i ∣ den i :=
      Int.modEq_zero_iff_dvd.mp ((hd i).trans (hden i).modEq_zero_int)
    have hnot : ¬ q i ∣ num i := by
      intro h
      exact hnum i (Int.modEq_zero_iff_dvd.mp ((hn i).symm.trans h.modEq_zero_int))
    exact no_integral_coordinate_at_pole hdiv hnot ⟨t, heq⟩
  · intro i h
    exact htarget i (Int.modEq_zero_iff_dvd.mp ((ht i).symm.trans h.modEq_zero_int))

/-- The affine progression assembled to exclude poles has no fixed
common prime divisor. At primes of its modulus use the prescribed value.
At other primes the progression reaches the residue of the base point. -/
theorem no_fixed_prime_on_affine_progression {σ ι : Type*}
    (H : ι → MvPolynomial σ ℤ) (s₀ r : σ → ℤ) (M : ℤ)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval s₀)
    (hresidue : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ M → ∃ j, ¬ (p : ℤ) ∣ (H j).eval r) :
    ∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j, ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + M*t i) := by
  intro p hp
  by_cases hm : (p : ℤ) ∣ M
  · obtain ⟨j,hj⟩ := hresidue p hp hm
    exact ⟨fun _ => 0, j, by simpa using hj⟩
  · letI : Fact p.Prime := ⟨hp⟩
    let z (i : σ) : ZMod p := ((s₀ i : ZMod p)-(r i : ZMod p))/(M : ZMod p)
    let t (i : σ) : ℤ := (z i).val
    have hm0 : (M : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
    have ht (i : σ) : (t i : ZMod p) = z i := by
      dsimp only [t]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hpoint (i : σ) : ((r i + M*t i : ℤ) : ZMod p) = (s₀ i : ZMod p) := by
      rw [Int.cast_add, Int.cast_mul, ht, mul_comm (M : ZMod p)]
      simp only [z, div_mul_cancel₀ _ hm0]
      ring
    obtain ⟨j,hj⟩ := hbase p hp
    refine ⟨t, j, ?_⟩
    intro hd
    have hcast (v : σ → ℤ) :
        ((H j).eval v : ZMod p) = (H j).eval₂ (Int.castRingHom (ZMod p)) (fun i => (v i : ZMod p)) := by
      exact MvPolynomial.eval₂_comp (Int.castRingHom (ZMod p)) v (H j)
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [hcast, show (fun i => ((r i + M*t i : ℤ) : ZMod p)) = _ from funext hpoint, ← hcast] at he
    exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)

/-- Once the inverse coordinates are polynomial, the composition
verified on the integer points of a principal open is an identity. -/
theorem polynomial_inverse_identity_on_open {σ ι : Type*}
    (g : ι → MvPolynomial σ ℚ) (a : MvPolynomial ι ℚ) (b openPoly : MvPolynomial σ ℚ)
    (hopen : openPoly ≠ 0)
    (h : ∀ s : σ → ℤ, openPoly.eval (fun j => (s j : ℚ)) ≠ 0 →
      a.eval (fun i => (g i).eval (fun j => (s j : ℚ))) = b.eval (fun j => (s j : ℚ))) :
    MvPolynomial.aeval g a = b := by
  apply mul_left_cancel₀ hopen
  apply MvPolynomial.funext_set (fun _ => Set.range (Int.cast : ℤ → ℚ))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_range] at hx
  choose s hs using hx
  have he : (fun j => (s j : ℚ)) = x := funext hs
  simp only [map_mul]
  by_cases hzero : openPoly.eval x = 0
  · simp only [hzero, zero_mul]
  · have hpoint := h s (he.symm ▸ hzero)
    rw [he] at hpoint
    have hcomp : (MvPolynomial.eval x).comp (MvPolynomial.aeval g).toRingHom =
        MvPolynomial.eval (fun i => (g i).eval x) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        simp
    rw [show MvPolynomial.eval x (MvPolynomial.aeval g a) =
      MvPolynomial.eval (fun i => (g i).eval x) a from DFunLike.congr_fun hcomp a, hpoint]

/-- A prime factor of a denominator has an algebraic zero where the
reduced numerator and some test coordinate are both nonzero. -/
theorem exists_algebraic_pole_witness {σ ι K : Type*} [Finite σ] [Field K]
    [Algebra ℚ K] [IsAlgClosed K]
    (H : ι → MvPolynomial σ ℚ) (p numerator denominator : MvPolynomial σ ℚ)
    (hp : Prime p) (hd : p ∣ denominator) (hn : ¬ p ∣ numerator)
    (hH : ∃ j, ¬ p ∣ H j) :
    ∃ x : σ → K, MvPolynomial.aeval x denominator = 0 ∧
      MvPolynomial.aeval x numerator ≠ 0 ∧ ∃ j, MvPolynomial.aeval x (H j) ≠ 0 := by
  obtain ⟨j,hj⟩ := hH
  let I := Ideal.span ({p} : Set (MvPolynomial σ ℚ))
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hnmem : numerator * H j ∉ I := by
    intro h
    exact (hp.dvd_mul.mp (Ideal.mem_span_singleton.mp h)).elim hn hj
  have hx : ∃ x ∈ MvPolynomial.zeroLocus K I, MvPolynomial.aeval x (numerator * H j) ≠ 0 := by
    by_contra! h
    have hm := MvPolynomial.mem_vanishingIdeal_iff.mpr h
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hm
    exact hnmem hm
  obtain ⟨x,hx,hne⟩ := hx
  rw [map_mul] at hne
  exact ⟨x, hx _ (Ideal.mem_span_singleton.mpr hd),
    fun h => hne (by rw [h, zero_mul]), j, fun h => hne (by rw [h, mul_zero])⟩

/-- A nonpolynomial element of a fraction field has a denominator
with a prime factor that does not divide its numerator. -/
theorem fraction_nonpolynomial_has_pole {A F : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field F] [Algebra A F] [IsFractionRing A F]
    (x : F) (hx : x ∉ Set.range (algebraMap A F)) :
    ∃ a b p : A, Prime p ∧ p ∣ b ∧ ¬ p ∣ a ∧ b ≠ 0 ∧
      algebraMap A F a / algebraMap A F b = x := by
  let f := algebraMap A F
  have hinj := IsFractionRing.injective A F
  letI : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  obtain ⟨a₀,b₀,hb₀,hx₀⟩ := IsFractionRing.div_surjective A x
  have hb₀' : b₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₀
  let d := gcd a₀ b₀
  obtain ⟨a,ha⟩ : d ∣ a₀ := gcd_dvd_left a₀ b₀
  obtain ⟨b,hb⟩ : d ∣ b₀ := gcd_dvd_right a₀ b₀
  have hd : d ≠ 0 := left_ne_zero_of_mul (hb ▸ hb₀')
  have hb' : b ≠ 0 := right_ne_zero_of_mul (hb ▸ hb₀')
  have hdf : f d ≠ 0 := (map_ne_zero_iff f hinj).mpr hd
  have hbf : f b ≠ 0 := (map_ne_zero_iff f hinj).mpr hb'
  change f a₀ / f b₀ = x at hx₀
  have hred : f a / f b = x := by
    rwa [ha, hb, map_mul, map_mul, mul_div_mul_left _ _ hdf] at hx₀
  have hunit : ¬ IsUnit b := by
    intro hu
    obtain ⟨c,hc⟩ : b ∣ 1 := hu.dvd
    have hbc : f b * f c = 1 := by rw [← map_mul, ← hc, map_one]
    apply hx
    refine ⟨a*c, ?_⟩
    rw [← hred, eq_div_iff hbf, map_mul, mul_assoc, mul_comm (f c), hbc, mul_one]
  obtain ⟨p, hp, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hunit hb'
  refine ⟨a,b,p,hp.prime,hpb,fun hpa => ?_,hb',hred⟩
  have hdp : d*p ∣ d := dvd_gcd (ha ▸ mul_dvd_mul_left d hpa) (hb ▸ mul_dvd_mul_left d hpb)
  have hp1 : p ∣ 1 := (mul_dvd_mul_iff_left hd).mp (by simpa only [mul_one] using hdp)
  exact hp.not_isUnit (isUnit_iff_dvd_one.mpr hp1)

/-- Every nonpolynomial inverse coordinate yields an algebraic pole on
which at least one test coordinate is nonzero. -/
theorem exists_algebraic_pole_of_nonpolynomial {σ ι K : Type*} [Finite σ] [Field K]
    [Algebra ℚ K] [IsAlgClosed K] (H : ι → MvPolynomial σ ℚ)
    (hprimitive : ∀ p : MvPolynomial σ ℚ, Prime p → ∃ j, ¬ p ∣ H j)
    (x : FractionRing (MvPolynomial σ ℚ))
    (hx : x ∉ Set.range (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))) :
    ∃ (a b : MvPolynomial σ ℚ) (s : σ → K),
      algebraMap _ _ a / algebraMap _ _ b = x ∧
        MvPolynomial.aeval s b = 0 ∧ MvPolynomial.aeval s a ≠ 0 ∧
          ∃ j, MvPolynomial.aeval s (H j) ≠ 0 := by
  obtain ⟨a,b,p,hp,hd,hn,_,hfrac⟩ := fraction_nonpolynomial_has_pole x hx
  obtain ⟨s,hs⟩ := exists_algebraic_pole_witness (K := K) H p a b hp hd hn (hprimitive p hp)
  exact ⟨a,b,s,hfrac,hs⟩

end FourCubes.Minimum

module

public import FourCubes.MinimumRationalTableField
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

namespace FourCubes.Minimum

attribute [local instance 2000] OreLocalization.instAlgebra

open Algebra Cardinal MvPolynomial

private theorem trdeg_fraction_ring {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] :
    trdeg K (FractionRing R) = trdeg K R := by
  letI : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have h := trdeg_add_eq K R (A := FractionRing R)
  rw [trdeg_eq_zero (R := R) (A := FractionRing R),add_zero] at h
  exact h.symm

private theorem table_trdeg_of_equiv {k A D : Type}
    [Field k] [Field A] [Field D] [Algebra k A] [Algebra k D]
    (e : A ≃ₐ[k] D) : trdeg k A = trdeg k D := e.trdeg_eq

theorem minimum_rational_table_trdeg : trdeg ℚ minimumRationalTableField = 9 := by
  have h := @table_trdeg_of_equiv ℚ _ _ _ _ _ _ _ minimum_rational_table_nine_variables
  rw [← h, trdeg_fraction_ring, MvPolynomial.trdeg_of_isDomain]
  simp

/-- A domain parametrized by n polynomial generators has function field
of transcendence degree at most n. -/
theorem target_fraction_ring_trdeg_le {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    {n : ℕ} (a : MvPolynomial (Fin n) K →ₐ[K] R) (ha : Function.Surjective a) :
    trdeg K (FractionRing R) ≤ n := by
  rw [trdeg_fraction_ring]
  have h := trdeg_le_of_surjective a ha
  simpa [MvPolynomial.trdeg_of_isDomain] using h

/-- A genuine polynomial equation costs at least one in the
transcendence degree bound. -/
theorem target_fraction_ring_trdeg_lt {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    {n : ℕ} (a : MvPolynomial (Fin n) K →ₐ[K] R) (ha : Function.Surjective a)
    (P : MvPolynomial (Fin n) K) (hP : P ≠ 0) (hzero : a P = 0) :
    trdeg K (FractionRing R) < n := by
  rw [trdeg_fraction_ring]
  let x (i : Fin n) := a (X i)
  have hφ : aeval x = a := by
    ext i
    simp [x]
  have he : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval,hφ]
    exact (AlgHom.range_eq_top a).2 ha
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) R := by
    rw [he]
    refine ⟨fun z => ?_⟩
    exact isAlgebraic_algebraMap (⟨z, by simp⟩ : (⊤ : Subalgebra K R))
  apply lt_of_not_ge
  intro h
  have h' : #(Fin n) ≤ trdeg K R := by simpa using h
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K x h'
  have hinj := algebraicIndependent_iff_injective_aeval.mp hb.1
  rw [hφ] at hinj
  exact hP (hinj (hzero.trans (map_zero a).symm))

/-- If a finite type function field and its coefficient field have the
same finite transcendence degree over a common base, the relative
field extension is finite. -/
theorem fractionRing_finite_of_trdeg_le {K S R : Type} [Field K] [Field S] [Algebra K S]
    [CommRing R] [IsDomain R] [Algebra K R] [Algebra.FiniteType K R]
    [Algebra S (FractionRing R)] [IsScalarTower K S (FractionRing R)]
    (d : ℕ) (hd : trdeg K S = d) (hdim : trdeg K (FractionRing R) ≤ d) :
    FiniteDimensional S (FractionRing R) := by
  have hadd := trdeg_add_eq K S (A := FractionRing R)
  rw [hd] at hadd
  have hzero : trdeg S (FractionRing R) = 0 := by
    by_contra h
    have hpos : 1 ≤ trdeg S (FractionRing R) := Cardinal.one_le_iff_ne_zero.mpr h
    have hsum : (d : Cardinal) + 1 ≤ d + trdeg S (FractionRing R) := add_le_add le_rfl hpos
    have hbad := hsum.trans (hadd.le.trans hdim)
    have hbad' : d + 1 ≤ d := by exact_mod_cast hbad
    omega
  letI : Algebra.IsAlgebraic S (FractionRing R) := trdeg_eq_zero_iff.mp hzero
  letI : Algebra.EssFiniteType K (FractionRing R) := inferInstance
  letI : Algebra.EssFiniteType S (FractionRing R) := Algebra.EssFiniteType.of_comp K S (FractionRing R)
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end FourCubes.Minimum
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace FourCubes.Minimum

open Polynomial

/-- If coefficient specialization preserves the full degree of a
nonzero product, it preserves the degree of each factor. -/
theorem factor_degrees_of_full_specialization
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (a b : R[X])
    (hne : (a*b).map f ≠ 0)
    (hdeg : ((a*b).map f).natDegree = (a*b).natDegree) :
    (a.map f).natDegree = a.natDegree ∧ (b.map f).natDegree = b.natDegree := by
  have ham : a.map f ≠ 0 := by
    intro h
    apply hne
    simp [h]
  have hbm : b.map f ≠ 0 := by
    intro h
    apply hne
    simp [h]
  have ha : a ≠ 0 := by
    rintro rfl
    simp at ham
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hbm
  have hla : (a.map f).natDegree ≤ a.natDegree := natDegree_map_le
  have hlb : (b.map f).natDegree ≤ b.natDegree := natDegree_map_le
  rw [Polynomial.map_mul, natDegree_mul ham hbm, natDegree_mul ha hb] at hdeg
  omega

/-- An irreducible specialization of full degree rules out every
factorization of the original polynomial into two positive-degree factors. -/
theorem no_positive_degree_factorization_of_specialization
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (a b : R[X])
    (hirr : Irreducible ((a*b).map f))
    (hdeg : ((a*b).map f).natDegree = (a*b).natDegree) :
    a.natDegree = 0 ∨ b.natDegree = 0 := by
  obtain ⟨ha, hb⟩ := factor_degrees_of_full_specialization f a b hirr.ne_zero hdeg
  obtain hu | hu := hirr.isUnit_or_isUnit (Polynomial.map_mul f)
  · exact Or.inl (ha.symm.trans (natDegree_eq_zero_of_isUnit hu))
  · exact Or.inr (hb.symm.trans (natDegree_eq_zero_of_isUnit hu))

/-- Gauss's lemma lifts the specialization test from primitive polynomials
over the coefficient ring to polynomials over its fraction field. -/
theorem fraction_irreducible_of_full_specialization
    {R S K : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    [CommRing S] [IsDomain S] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R →+* S) (p : R[X]) (hp : p.IsPrimitive)
    (hirr : Irreducible (p.map f)) (hdeg : (p.map f).natDegree = p.natDegree) :
    Irreducible (p.map (algebraMap R K)) := by
  apply (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
  refine ⟨fun hu => hirr.not_isUnit (hu.map (Polynomial.mapRingHom f)), ?_⟩
  intro a b hab
  have hfactor := no_positive_degree_factorization_of_specialization
    f a b (hab ▸ hirr) (hab ▸ hdeg)
  rw [isPrimitive_iff_isUnit_of_C_dvd] at hp
  rcases hfactor with ha | hb
  · left
    rw [eq_C_of_natDegree_eq_zero ha]
    exact IsUnit.map C (hp (a.coeff 0) ⟨b, by
      simpa only [← eq_C_of_natDegree_eq_zero ha] using hab⟩)
  · right
    rw [eq_C_of_natDegree_eq_zero hb]
    exact IsUnit.map C (hp (b.coeff 0) ⟨a, by
      simpa only [← eq_C_of_natDegree_eq_zero hb, mul_comm] using hab⟩)

/-- Concretely, evaluate the line parameter at a rational value while
keeping the inverse-branch variable polynomial. -/
theorem rational_line_irreducible_of_specialization
    (p : Polynomial (Polynomial ℚ)) (hp : p.IsPrimitive) (t₀ : ℚ)
    (hirr : Irreducible (p.map (evalRingHom t₀)))
    (hdeg : (p.map (evalRingHom t₀)).natDegree = p.natDegree) :
    Irreducible (p.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) :=
  fraction_irreducible_of_full_specialization (evalRingHom t₀) p hp hirr hdeg

end FourCubes.Minimum

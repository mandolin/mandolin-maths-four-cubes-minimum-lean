module

public import FourCubes.PolynomialEliminant
public import FourCubes.PolynomialShear
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

namespace IntegerBoxSieve

open MvPolynomial

/-- Algebraic data for counting common zeroes of a finite integral
polynomial family by projection along one coordinate. -/
structure EliminationCertificate {n : ℕ} {ι : Type*}
    (H : ι → MvPolynomial (Fin (n+1)) ℤ) (first : ι) where
  direction : Fin n → ℤ
  eliminant : MvPolynomial (Fin n) ℤ
  eliminant_ne : eliminant ≠ 0
  mem_span : Polynomial.C eliminant ∈
    Ideal.span (Set.range fun i => shearedPolynomial direction (H i))
  leadingConstant : ℤ
  leadingConstant_ne : leadingConstant ≠ 0
  leadingCoeff_eq : (shearedPolynomial direction (H first)).leadingCoeff = C leadingConstant

/-- A polynomial family with no common nonconstant rational divisor
admits integral elimination data with a constant leading coefficient. -/
theorem exists_eliminationCertificate {n : ℕ} {ι : Type*}
    (H : ι → MvPolynomial (Fin (n+1)) ℤ) (first : ι) (hfirst : H first ≠ 0)
    (hcoprime : ∀ d : MvPolynomial (Fin (n+1)) ℚ,
      (∀ i, d ∣ map (Int.castRingHom ℚ) (H i)) → IsUnit d) :
    Nonempty (EliminationCertificate H first) := by
  classical
  obtain ⟨c,a,ha,hl⟩ := exists_shear_constant_leadingCoeff (H first) hfirst
  let F (i : ι) := shearedPolynomial c (H i)
  let Q := shearedPolynomial (fun i => (c i : ℚ))
  let f := map (σ := Fin n) (Int.castRingHom ℚ)
  letI : NormalizedGCDMonoid (MvPolynomial (Fin n) ℤ) := Classical.arbitrary _
  have hdeg (d : Polynomial (MvPolynomial (Fin n) ℤ)) (h : ∀ i, d ∣ F i) :
      d.natDegree = 0 := by
    have hdiv (i : ι) : Q.symm (d.map f) ∣ map (Int.castRingHom ℚ) (H i) := by
      have hi := map_dvd Q.symm (map_dvd (Polynomial.mapRingHom f) (h i))
      change Q.symm (d.map f) ∣ Q.symm ((F i).map f) at hi
      rw [shearedPolynomial_map] at hi
      change Q.symm (d.map f) ∣ Q.symm (Q (map (Int.castRingHom ℚ) (H i))) at hi
      rwa [AlgEquiv.symm_apply_apply] at hi
    have hu : IsUnit (d.map f) := by
      simpa only [AlgEquiv.apply_symm_apply] using (hcoprime _ hdiv).map Q
    have hmap : (d.map f).natDegree = d.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ Int.cast_injective) _
    exact hmap ▸ Polynomial.natDegree_eq_zero_of_isUnit hu
  obtain ⟨E,hE,hmem⟩ := exists_constant_mem_span F
    ⟨first,(map_ne_zero_iff (shearedPolynomial c) (shearedPolynomial c).injective).mpr hfirst⟩ hdeg
  exact ⟨⟨c,E,hE,hmem,a,ha,hl⟩⟩

/-- A common zero above the base point `u` forces the eliminant to
vanish there. This works over any specialization of the coefficients. -/
theorem EliminationCertificate.eval_eliminant_of_common_zero {n : ℕ} {ι : Type*}
    {H : ι → MvPolynomial (Fin (n+1)) ℤ} {first : ι}
    (C₀ : EliminationCertificate H first) {R : Type*} [CommRing R]
    (g : ℤ →+* R) (u : Fin n → R) (t : R)
    (h : ∀ i, (map g (H i)).eval (Fin.cases t (fun j => u j + g (C₀.direction j)*t)) = 0) :
    (map g C₀.eliminant).eval u = 0 := by
  let φ := (Polynomial.evalRingHom t).comp
    ((Polynomial.mapRingHom (eval u)).comp (Polynomial.mapRingHom (map g)))
  have hJ : Ideal.span (Set.range fun i => shearedPolynomial C₀.direction (H i)) ≤
      RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change shearedPolynomial C₀.direction (H i) ∈ RingHom.ker φ
    rw [RingHom.mem_ker]
    change ((((shearedPolynomial C₀.direction (H i)).map (map g)).map (eval u)).eval t) = 0
    rw [shearedPolynomial_map,shearedPolynomial_eval]
    exact h i
  have he := hJ C₀.mem_span
  rw [RingHom.mem_ker] at he
  change (((Polynomial.C C₀.eliminant).map (map g)).map (eval u)).eval t = 0 at he
  simpa only [Polynomial.map_C,Polynomial.eval_C] using he

/-- If a common integer divisor divides the values at a point, it
divides the eliminant at the projected point. -/
theorem EliminationCertificate.dvd_eval_eliminant {n : ℕ} {ι : Type*}
    {H : ι → MvPolynomial (Fin (n+1)) ℤ} {first : ι}
    (C₀ : EliminationCertificate H first) (u : Fin n → ℤ) (t p : ℤ)
    (h : ∀ i, p ∣ (H i).eval (Fin.cases t (fun j => u j + C₀.direction j*t))) :
    p ∣ C₀.eliminant.eval u := by
  let φ := (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (eval u))
  have hJ : Ideal.span (Set.range fun i => shearedPolynomial C₀.direction (H i)) ≤
      (Ideal.span ({p} : Set ℤ)).comap φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (shearedPolynomial C₀.direction (H i)) ∈ Ideal.span {p}
    rw [Ideal.mem_span_singleton]
    change p ∣ ((shearedPolynomial C₀.direction (H i)).map (eval u)).eval t
    rw [shearedPolynomial_eval]
    exact h i
  have he := hJ C₀.mem_span
  change ((Polynomial.C C₀.eliminant).map (eval u)).eval t ∈ Ideal.span {p} at he
  simpa only [Polynomial.map_C,Polynomial.eval_C,Ideal.mem_span_singleton] using he

/-- In the transformed coordinates, the previous distinguished
coordinate is the univariate coordinate. -/
def shearAssignment {R : Type*} [Ring R] {n : ℕ} (c : Fin n → R) :
    (Fin (n+1) → R) ≃ ((Fin n → R) × R) where
  toFun x := (fun i => x i.succ - c i*x 0, x 0)
  invFun x := Fin.cases x.2 (fun i => x.1 i + c i*x.2)
  left_inv x := by funext i; cases i using Fin.cases <;> simp
  right_inv x := by ext i <;> simp

end IntegerBoxSieve

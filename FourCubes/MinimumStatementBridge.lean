module

public import FourCubes.MinimumCoprimeCertificate
public import FourCubes.MinimumStatement
public import FourCubes.MinimumAttainment

@[expose] public section


namespace FourCubes.Minimum

open MvPolynomial

def MinimumStatementBridgeAux_vector {R : Type*} (q : Quadruple R) : Fin 4 → R := ![q.x,q.y,q.z,q.w]
def MinimumStatementBridgeAux_tuple {R : Type*} (x : Fin 4 → R) : Quadruple R := ⟨x 0,x 1,x 2,x 3⟩

private theorem tuple_vector {R : Type*} (q : Quadruple R) : MinimumStatementBridgeAux_tuple (MinimumStatementBridgeAux_vector q) = q := by
  cases q
  rfl

private theorem vector_injective {R : Type*} : Function.Injective (MinimumStatementBridgeAux_vector (R := R)) :=
  fun a b h => (tuple_vector a).symm.trans ((congrArg MinimumStatementBridgeAux_tuple h).trans (tuple_vector b))

private theorem vector_tuple {R : Type*} (x : Fin 4 → R) : MinimumStatementBridgeAux_vector (MinimumStatementBridgeAux_tuple x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem vector_map {R S : Type*} (f : R → S) (q : Quadruple R) (i : Fin 4) :
    MinimumStatementBridgeAux_vector (q.map f) i = f (MinimumStatementBridgeAux_vector q i) := by
  fin_cases i <;> rfl

private theorem vector_permute {R : Type*} (q : Quadruple R) (π : Equiv.Perm (Fin 4))
    (i : Fin 4) : MinimumStatementBridgeAux_vector (minimumPermuteQuadruple π q) i = MinimumStatementBridgeAux_vector q (π i) := by
  fin_cases i <;> rfl

private theorem cubeSum_eq_sum {R : Type*} [CommRing R] (q : Quadruple R) :
    q.cubeSum = ∑ i, (MinimumStatementBridgeAux_vector q i)^3 := by
  simp [MinimumStatementBridgeAux_vector,Quadruple.cubeSum,Fin.sum_univ_succ,add_assoc]

private theorem primitive_iff_content_one (q : Quadruple ℤ) :
    FourCubesStatement.IsPrimitive (MinimumStatementBridgeAux_vector q) ↔ q.content = 1 := by
  constructor
  · intro h
    have hd := Quadruple.dvd_content_iff.mp (dvd_refl q.content)
    have hn : q.content ∣ 1 := h q.content (fun i => by
      fin_cases i
      exacts [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2])
    exact Int.dvd_antisymm q.content_nonneg (by decide) hn (one_dvd _)
  · intro h d hd
    have hdiv : d ∣ q.content := Quadruple.dvd_content_iff.mpr ⟨hd 0,hd 1,hd 2,hd 3⟩
    exact h ▸ hdiv

private theorem covers_statement_iff (T : (Fin 4 → ℤ) → Prop) (bound : ℕ) :
    FourCubesStatement.HasCover T bound ↔
      HasIntegerValuedPolynomialCoverWithin (fun q => T (MinimumStatementBridgeAux_vector q)) bound := by
  constructor
  · rintro ⟨m,n,f,hn,hsol,hvalue,hcover⟩
    refine ⟨m,n,fun b => MinimumStatementBridgeAux_tuple (f b),hn,?_,?_,?_⟩
    · intro b t
      rw [cubeSum_eq_sum]
      simpa only [vector_map,vector_tuple] using hsol b t
    · intro b t
      obtain ⟨v,hv⟩ := hvalue b t
      refine ⟨MinimumStatementBridgeAux_tuple v,?_⟩
      apply vector_injective
      funext i
      simpa only [vector_map, vector_tuple, Int.coe_castRingHom] using hv i
    · intro q hq hT
      have hsolq : FourCubesStatement.IsSolution (MinimumStatementBridgeAux_vector q) := by
        unfold FourCubesStatement.IsSolution
        rw [← cubeSum_eq_sum]
        exact hq
      obtain ⟨b,t,π,h⟩ := hcover (MinimumStatementBridgeAux_vector q) hsolq hT
      refine ⟨b,t,π,?_⟩
      have he : MinimumStatementBridgeAux_vector (minimumPermuteQuadruple π ((MinimumStatementBridgeAux_tuple (f b)).map (eval fun i => (t i : ℚ)))) =
          MinimumStatementBridgeAux_vector (q.map (Int.castRingHom ℚ)) := by
        funext i
        simpa only [vector_permute, vector_map, vector_tuple, Int.coe_castRingHom] using h i
      exact (tuple_vector _).symm.trans ((congrArg MinimumStatementBridgeAux_tuple he).trans (tuple_vector _))
  · rintro ⟨m,n,f,hn,hsol,hvalue,hcover⟩
    refine ⟨m,n,fun b => MinimumStatementBridgeAux_vector (f b),hn,?_,?_,?_⟩
    · intro b t
      simpa only [cubeSum_eq_sum,vector_map] using hsol b t
    · intro b t
      obtain ⟨v,hv⟩ := hvalue b t
      refine ⟨MinimumStatementBridgeAux_vector v,fun i => ?_⟩
      simpa only [vector_map, Int.coe_castRingHom] using congrArg (fun w => MinimumStatementBridgeAux_vector w i) hv
    · intro q hq hT
      have hsolq : (MinimumStatementBridgeAux_tuple q).cubeSum = 0 := by rwa [cubeSum_eq_sum,vector_tuple]
      obtain ⟨b,t,π,h⟩ := hcover (MinimumStatementBridgeAux_tuple q) hsolq (by change T (MinimumStatementBridgeAux_vector (MinimumStatementBridgeAux_tuple q)); rwa [vector_tuple])
      refine ⟨b,t,π,fun i => ?_⟩
      simpa only [vector_permute, vector_map, vector_tuple, Int.coe_castRingHom] using congrArg (fun w => MinimumStatementBridgeAux_vector w i) h

/-- Both minimum-parameter statements follow from the finite primitive
test-point avoidance needed in the inverse-branch argument. -/
theorem sharp_parameters_of_root_avoidance (hRoots : MinimumPrimitiveRootAvoidance) :
    FourCubesStatement.SharpParameters := by
  unfold FourCubesStatement.SharpParameters
  simp only [covers_statement_iff, primitive_iff_content_one]
  exact ⟨primitive_integer_valued_minimum_parameter_count_of_root_avoidance hRoots,
    all_integer_valued_minimum_parameter_count_of_root_avoidance hRoots⟩

theorem sharp_parameters_of_density (hHilbert : MinimumHilbertRootDensity)
    (hCoprime : MinimumCoprimeValueDensity) : FourCubesStatement.SharpParameters :=
  sharp_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_density hHilbert hCoprime)

/-- The sharp parameter counts via Schinzel's fresh-prime form of
Hilbert irreducibility with one residue nonvanishing condition. -/
theorem sharp_parameters_of_prime_avoidance (hHilbert : MinimumHilbertPrimeAvoidance) :
    FourCubesStatement.SharpParameters :=
  sharp_parameters_of_root_avoidance (minimum_primitive_root_avoidance_of_primes hHilbert)


/-- The sharp parameter counts with the coprime-value sieve discharged. -/
theorem sharp_parameters_of_hilbert_density (hHilbert : MinimumHilbertRootDensity) :
    FourCubesStatement.SharpParameters :=
  sharp_parameters_of_density hHilbert minimum_coprime_value_density

end FourCubes.Minimum

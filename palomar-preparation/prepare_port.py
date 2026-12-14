#!/usr/bin/env python3
"""Prepare a deterministic experimental Palomar port of the proved source.
This only creates a separate staging directory; it never edits main or uploads to Palomar.
"""
import hashlib,json,re,shutil,subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
out=Path(sys.argv[1]).resolve()
assert not out.exists()
out.mkdir(parents=True)
baseline="e3798b47801326642cb07a4144659451c6d20438"
subprocess.run(["git","diff","--exit-code",baseline,"HEAD","--","FourCubes","FourCubes.lean","POLY","TauCeti","ChebotarevBridge.lean"],cwd=root,check=True)
for p in ("FourCubes","POLY","third-party"):
    shutil.copytree(root/p,out/p)
for p in ("FourCubes.lean","ChebotarevBridge.lean","LICENSE","NOTICE"):
    shutil.copy2(root/p,out/p)
# The old local adapted Kronecker file has a TauCeti-prefixed module path.
# Keep its mathematical contents, but give it a project-owned import path
# to avoid colliding with the upstream Lake library's namespace.
shutil.copy2(root/"TauCeti/RingTheory/MvPolynomial/Kronecker.lean",out/"FourCubes/Kronecker.lean")
def port(p):
    s=p.read_text(encoding="utf-8")
    old=s
    s=s.replace("import TauCeti.RingTheory.MvPolynomial.Kronecker","import FourCubes.Kronecker")
    if p.name=="ChebotarevBridge.lean":
        s=s.replace("import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity",
                    "import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity\nimport TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting")
        s=s.replace("import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet",
                    "import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet")
        assert "Definitions.hex_" not in s
    # Lean 4.35 / Mathlib compatibility repairs from run 49354937993.
    # Only the generated candidate is changed; the accepted source is unchanged.
    def replace_once(a,b):
        nonlocal s
        assert s.count(a)==1,(p,a,s.count(a))
        s=s.replace(a,b,1)
    if p.name=="FiniteFieldElimination.lean":
        replace_once("public import Mathlib.Algebra.MvPolynomial.SchwartzZippel",
                     "public import Mathlib.Algebra.MvPolynomial.SchwartzZippel\npublic import Mathlib.Algebra.Polynomial.Roots")
    if p.name=="PolynomialShear.lean":
        replace_once("rw [h,coeff_zero] at hcoeff","rw [h,MvPolynomial.coeff_zero] at hcoeff")
    if p.name=="IntegerSieveProduct.lean":
        replace_once("Finset.prod_le_prod_of_subset_of_le_one hA","Finset.prod_le_prod_of_subset_of_le_one₀ hA")
    if p.name=="HilbertIntegral.lean":
        replace_once("Finset.prod_le_prod (fun _ _ ↦ house_nonneg _)","Finset.prod_le_prod₀ (fun _ _ ↦ house_nonneg _)")
        if "public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset" not in s:
            replace_once("public import Mathlib.NumberTheory.NumberField.House",
                         "public import Mathlib.NumberTheory.NumberField.House\npublic import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset")
    if p.name=="Forward.lean":
        # Expose precisely the same formula support definitions as the registered
        # main-paper port, plus the additional definitions used by the minimum proof.
        # This is a change to visibility, not to a defining expression.
        s,n=re.subn(r"(?m)^private ((?:noncomputable )?def )",r"\1",s)
        assert n==16,(p,n)
        replace_once("private structure SixFactors (R : Type*) where",
                     "structure SixFactors (R : Type*) where")
        # Preserve explicit integer type on zero factors in the degeneracy proof.
        s,n=re.subn(r"(?m)(have h[1-6] : \(factors p\)\.h[1-6] = scalar) 0 := by",r"\1 (0 : ℤ) := by",s)
        assert n==6,(p,n)
    if p.name=="ChebotarevBridge.lean":
        # New Tau Ceti exposes the exact consequences through public lemmas;
        # do not unfold opaque cross-module definitions.
        start=s.index("private theorem primeCount_eq_card")
        end=s.index("theorem hia_infinite_frobeniusPrimeSet",start)
        s=s[:start]+s[end:]
        start=s.index("  classical\n  let S := frobeniusPrimeSet")
        end=s.index("/-- A representative",start)
        s=s[:start]+"""  classical
  have hDensity := DensityInputs.frobenius_density (K := K) L C
  apply hDensity.infinite
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  haveI : Nonempty (ConjClasses.mk σ).carrier := ⟨⟨σ, ConjClasses.mem_carrier_mk⟩⟩
  have hpos : 0 < (Nat.card (ConjClasses.mk σ).carrier : ℝ) / Nat.card (L ≃ₐ[K] L) :=
    div_pos (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)
  exact hpos.ne'

"""+s[end:]
        start=s.index("  obtain ⟨hur, hC⟩ := h")
        end=s.index("end NumberField.Chebotarev",start)
        s=s[:start]+"""  exact exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h

"""+s[end:]
    # Compatibility repairs confirmed necessary by run 49360143984.
    if p.name=="MinimumGradedSquare.lean":
        # Invert the nonzero scalar directly, so no Module.IsTorsionFree
        # inference is needed. The statement and all assumptions stay fixed.
        replace_once("    exact (smul_eq_zero.mp h).resolve_right (hne i)",
                     """    by_contra hci
    have hz := congrArg (fun a : A => (coeff i)⁻¹ • a) h
    rw [smul_smul, inv_mul_cancel₀ hci, one_smul, smul_zero] at hz
    exact hne i hz""")
        replace_once("rw [coeff_weightedHomogeneousComponent, coeff_zero]",
                     "rw [coeff_weightedHomogeneousComponent, MvPolynomial.coeff_zero]")
    if p.name=="MinimumGcdTable.lean":
        # Public statements and exposed definition bodies reference the
        # former private helpers. Give them a file-specific prefix, so other
        # modules' private aliases (especially E) cannot collide.
        pattern=r"(?m)^private ((?:noncomputable )?(?:def|abbrev) )([A-Za-z][A-Za-z0-9_]*)(?=\b)"
        names=[m.group(2) for m in re.finditer(pattern,s)]
        assert len(names)==20 and len(set(names))==20,(p,names)
        # All names are file-local in the baseline; preserve public theorem names.
        for name in names:
            s=re.sub(r"(?<![\w.'])"+re.escape(name)+r"(?![\w'])",
                     lambda _: "gcdTable_"+name,s)
        s,n=re.subn(r"(?m)^private ((?:noncomputable )?(?:def|abbrev) gcdTable_)",r"\1",s)
        assert n==20,(p,n)
        for name in names:
            assert not re.search(r"(?<![\w.'])"+re.escape(name)+r"(?![\w'])",s),(p,name)
    # Run 49364466803: MinimumGradedSquare and MinimumGcdTable now build.
    # MinimumTestFamily is the next frontier. Proactively port the same
    # visibility pattern in audited downstream modules, using unique names
    # rather than introducing common aliases (E, K, etc.) into the namespace.
    visibility_counts = {"MinimumTestFamily":27, "MinimumTestFunctionField":1, "MinimumRationalFunctionField":2, "MinimumCoverGcd":8, "MinimumGcdNormalization":2, "MinimumPolynomialNorm":4, "MinimumPrimitiveCover":2, "MinimumContent":1, "MinimumBranchDenominator":1, "MinimumCoprimeCertificate":1, "MinimumCoprimeSieve":1, "MinimumMultiplier":3, "MinimumPoleResidue":1, "MinimumAttainment":1, "MinimumHilbertNormalization":1, "MinimumIntegerCover":1, "MinimumStatementBridge":2, "MinimumTableVariety":2}
    if p.stem in visibility_counts:
        pattern=r"(?m)^private ((?:noncomputable )?(?:def|abbrev|structure|class|inductive) )([^\W\d]\w*)(?=\b)"
        names=[m.group(2) for m in re.finditer(pattern,s)]
        assert len(names)==visibility_counts[p.stem] and len(set(names))==len(names),(p,names)
        prefix=p.stem+"Aux_"
        for name in names:
            # Standalone identifiers, not fragments of public names.
            # Qualified projections and foreign named arguments are untouched.
            s=re.sub(r"(?<![\w.'])"+re.escape(name)+r"(?![\w'])",
                     lambda _: prefix+name,s)
        s,n=re.subn(r"(?m)^private ((?:noncomputable )?(?:def|abbrev|structure|class|inductive) "+prefix+r")",r"\1",s)
        assert n==len(names),(p,n,names)
    if p.stem=="MinimumRationalTableField":
        # This module deliberately uses short aliases f,b,e,y,K,L etc.,
        # some of which are shadowed by local binders or named arguments.
        # Qualify only the *declarations* and open their dedicated namespace
        # locally instead of globally replacing occurrences of those tokens.
        pattern=r"(?m)^private ((?:noncomputable )?(?:def|abbrev) )([^\W\d]\w*)(?=\b)"
        names=[m.group(2) for m in re.finditer(pattern,s)]
        assert len(names)==20,(p,names)
        s,n=re.subn(pattern,lambda m:m.group(1)+"RationalTableAux."+m.group(2),s)
        assert n==20,(p,n)
        replace_once("abbrev RationalTableAux.E := Eisenstein.IntegerRing",
                     "abbrev RationalTableAux.E := Eisenstein.IntegerRing\nopen RationalTableAux")
        replace_once("private instance : CharZero K := Algebra.charZero_of_charZero ℚ K",
                     "def RationalTableAux.instCharZero : CharZero K := Algebra.charZero_of_charZero ℚ K\nattribute [local instance] RationalTableAux.instCharZero")
    # Run 49366058791: the TestFamily and TestFunctionField now compile.
    # Public exposed data definitions cannot depend on inaccessible local
    # proof names in their elaborated bodies (not merely their types).
    # Promote only the private proof declarations actually referenced by
    # those data definitions, preserving the original proof expressions.
    proof_visibility = {"MinimumRationalFunctionField":["minimum_ordinary_polynomial_extension_injective"],"MinimumCoverGcd":["fromIntegral_injective"],"MinimumHilbertNormalization":["scaleRoots_eval_div"],"MinimumTableVariety":["minimum_table_field_map_aeval"],"MinimumRationalTableField":["omega_relation_L","omega_outside_rational_functions","j_algebraMap"]}
    if p.stem in proof_visibility:
        for name in proof_visibility[p.stem]:
            newname=p.stem+"Proof_"+name
            pattern=r"(?m)^private theorem "+re.escape(name)+r"(?=\s|:)"
            s,n=re.subn(pattern,"theorem "+newname,s)
            assert n==1,(p,name,n)
            s=re.sub(r"(?<![\w.'])"+re.escape(name)+r"(?![\w'])",lambda _:newname,s)
    # Run 49368542138: the fraction-field embeddings now compile.
    # The remaining reported module is MinimumRationalTableField. In 4.35
    # the rational algebra instances on a fraction field can be propositionally
    # equal without being definitionally equal. Use uniqueness of rational
    # ring homomorphisms rather than unfolding opaque localization internals.
    if p.stem=="MinimumRationalTableField":
        replace_once("import FourCubes.MinimumBranchDegree",
                     "import FourCubes.MinimumBranchDegree\nimport Mathlib.Algebra.Algebra.Rat")
        replace_once("(coeff m p).im","(p.coeff m).im")
        replace_once("attribute [local instance] RationalTableAux.instCharZero",
                     """attribute [local instance] RationalTableAux.instCharZero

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
  (hx.aevalEquivField.trans (IntermediateField.equivOfEq hT)).toRingEquiv""")
        replace_once("""  change j (qinc (C c)) = _
  rw [minimum_ordinary_field_embedding_polynomial, map_C, rational_cast_hom_eq]
  exact (IsScalarTower.toAlgHom K B L).commutes (algebraMap ℚ K c)""",
                     """  calc
    j (algebraMap ℚ F c) = algebraMap ℚ L c := j.map_rat_algebraMap c
    _ = ιK (algebraMap ℚ K c) := (ιK.map_rat_algebraMap c).symm""")
        replace_once("  exact h.aevalEquivField.trans (IntermediateField.equivOfEq heq)",
                     """  let r := RationalTableAux.independentGeneratorsRingEquiv h heq
  exact @RationalTableAux.ratAlgEquivOfRingEquiv _ _ _ _ _ _ r""")
        replace_once("        exact (MinimumRationalTableFieldProof_j_algebraMap c).symm",
                     """        rw [qinc.map_rat_algebraMap]
        exact (MinimumRationalTableFieldProof_j_algebraMap c).symm""")
    # Run 49375229585: MinimumRationalTableField has now passed.
    # Keep its inherited localization algebra when consuming its exported
    # objects downstream. Use ring maps for the intermediate construction,
    # and prove rational scalar compatibility via the generic helper.
    if p.stem in {"MinimumBranchDimension","MinimumTableVariety","MinimumBranchComponents","MinimumBranchDenominator","MinimumDensity","MinimumBranchCounting"}:
        replace_once("namespace FourCubes.Minimum\n",
                     "namespace FourCubes.Minimum\n\nattribute [local instance 2000] OreLocalization.instAlgebra\n")
    if p.stem=="MinimumBranchDimension":
        replace_once("""theorem minimum_rational_table_trdeg : trdeg ℚ minimumRationalTableField = 9 := by
  rw [← minimum_rational_table_nine_variables.trdeg_eq, trdeg_fraction_ring,
    MvPolynomial.trdeg_of_isDomain]
  simp""",
                     """private theorem table_trdeg_of_equiv {k A D : Type}
    [Field k] [Field A] [Field D] [Algebra k A] [Algebra k D]
    (e : A ≃ₐ[k] D) : trdeg k A = trdeg k D := e.trdeg_eq

theorem minimum_rational_table_trdeg : trdeg ℚ minimumRationalTableField = 9 := by
  have h := @table_trdeg_of_equiv ℚ _ _ _ _ _ _ _ minimum_rational_table_nine_variables
  rw [← h, trdeg_fraction_ring, MvPolynomial.trdeg_of_isDomain]
  simp""")
    if p.stem=="MinimumTableVariety":
        replace_once("  refine ⟨AlgEquiv.ofBijective lift ⟨lift.injective,hs⟩, fun P => ?_⟩",
                     """  let r : Q ≃+* S := RingEquiv.ofBijective lift.toRingHom ⟨lift.injective,hs⟩
  let u : FractionRing MinimumTableCoordinateRing ≃ₐ[ℚ] minimumRationalTableField :=
    @RationalTableAux.ratAlgEquivOfRingEquiv _ _ _ _ _ _ r
  refine ⟨u, fun P => ?_⟩""")
    # Run 49377225079: MinimumBranchDimension passed. The remaining
    # MinimumTableVariety errors start at IsScalarTower.toAlgHom for the
    # algebra-adjoin inclusion. Use the actual underlying inclusion map
    # and prove compatibility over abstract rational-algebra instances.
    if p.stem=="MinimumTableVariety":
        replace_once("open MvPolynomial\n",
                     """open MvPolynomial

def MinimumTableVarietyAux_ratAlgHomOfRingHom {A D : Type*}
    [Semiring A] [Semiring D] [Algebra ℚ A] [Algebra ℚ D]
    (f : A →+* D) : A →ₐ[ℚ] D :=
  { f with commutes' := fun c => f.map_rat_algebraMap c }
""")
        replace_once("  let i : A →ₐ[ℚ] S := IsScalarTower.toAlgHom ℚ A S",
                     """  let i : A →ₐ[ℚ] S :=
    @MinimumTableVarietyAux_ratAlgHomOfRingHom _ _ _ _ _ _ (algebraMap A S)""")
    # Run 49381083237: the subfield's bundled val uses algebra', while
    # aeval uses the rational algebra inferred for the underlying field.
    # Equip the same inclusion with the latter structure before composing.
    if p.stem=="MinimumBranchComponents":
        replace_once("""    have h : minimumRationalTableField.val.comp (aeval w) = inc.comp (aeval inverse) := by
      ext j
      simpa only [AlgHom.comp_apply, aeval_X, inc, IsScalarTower.toAlgHom_apply, IntermediateField.coe_val] using hw j""",
                     """    let incl : minimumRationalTableField →ₐ[ℚ] MinimumOrdinaryFunctionField :=
      @MinimumTableVarietyAux_ratAlgHomOfRingHom _ _ _ _ _ _
        (algebraMap (↥minimumRationalTableField) MinimumOrdinaryFunctionField)
    have h : incl.comp (aeval w) = inc.comp (aeval inverse) := by
      ext j
      simp only [AlgHom.comp_apply, aeval_X]
      exact hw j""")
    # Run 49384366915: coeff_zero rewrites the coefficient function.
    # Reduce its application at the chosen monomial as well.
    if p.stem=="MinimumIntegerValuedCover":
        replace_once("    rw [← coeff_map, hzero, MvPolynomial.coeff_zero]",
                     "    rw [← coeff_map, hzero, MvPolynomial.coeff_zero] <;> rfl")
    # Convert remaining imports and headers for the module system.
    # All project imports are single-line imports. Keep the initial licence
    # comments before the module marker and preserve unaffected proof bodies.
    imports=list(re.finditer(r"(?m)^(?:public )?import [A-Za-z0-9_.]+[ \t]*$",s))
    assert imports,(p,"no import header")
    first,last=imports[0].start(),imports[-1].end()
    prefix,header,body=s[:first],s[first:last],s[last:]
    if not re.search(r"(?m)^module[ \t]*$",prefix):prefix+="module\n\n"
    header=re.sub(r"(?m)^import ","public import ",header)
    if not re.search(r"(?m)^(?:@\[expose\] )?public section[ \t]*$",body):
        body="\n\n@[expose] public section"+body
    else:
        body=re.sub(r"(?m)^public section[ \t]*$","@[expose] public section",body,count=1)
    s=prefix+header+body
    assert re.search(r"(?m)^module[ \t]*$",s)
    assert len(s.splitlines())<=10000,(p,"source line limit")
    p.write_text(s,encoding="utf-8")
    return {"file":str(p.relative_to(out)),"before":hashlib.sha256(old.encode()).hexdigest(),"after":hashlib.sha256(s.encode()).hexdigest()}
records=[port(p) for p in sorted(out.rglob("*.lean"))]
for p in ("Challenge.lean","Solution.lean","lakefile.toml","lake-manifest.json","lean-toolchain","comparator.json"):
    shutil.copy2(root/"palomar-preparation"/p,out/p)
# Diagnostic module deliberately separate from the Challenge.
(out/"PalomarUpstreamCheck.lean").write_text("""module
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting

#print axioms TauCeti.tendsto_primeCount_univ_atTop
#print axioms NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet
""")
(out/"port-report.json").write_text(json.dumps({"status":"experimental port; no verified verdict yet","baseline":baseline,"files":records,"upstream":"1f9b4414105d86e487a4ac4c3d3397076a44d0d2"},indent=2)+"\n")
print("PORT_PREPARED",len(records),"source modules")

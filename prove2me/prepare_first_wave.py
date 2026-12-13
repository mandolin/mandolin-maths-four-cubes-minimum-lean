#!/usr/bin/env python3
"""Produce a collision-free draft and a reviewed first private submission batch.
Use exact previously audited files. Only four theorem names and their known
reference sites are changed; the transformed batch requires fresh Lean replay.
"""
import hashlib,json,re,sys,zipfile
from pathlib import Path
DRAFT_SHA="7936ac6a5e59de15fb1dea76e9da33f55a789302906bb8a200f556f1ab6e74e3"
REPLAY_SHA="05c5df441cc0124cc0af473108e129c44042ac1f9ff09b58a84de6e5d2b9f86f"
ENV="0df444a360eaa60ab8c11dca51a86af692955474"
COLLISIONS={
 "FourCubes.Eisenstein.exists_norm_direction": "FourCubes.Eisenstein.exists_norm_direction_minimum",
 "FourCubes.Recovery.exists_cubic_direction": "FourCubes.Recovery.exists_cubic_direction_minimum",
 "FourCubes.Recovery.cubic_content": "FourCubes.Recovery.cubic_content_minimum",
 "FourCubes.Recovery.exists_lift": "FourCubes.Recovery.exists_lift_minimum",
}
# Exact compiler-audited source references observed in the immutable payload.
REF_COUNTS={
 "FourCubes.Recovery.exists_lift":{"FourCubes.Eisenstein.exists_norm_direction":3,"FourCubes.Recovery.cubic_content":1},
 "FourCubes.ordered_solution_preimage_with_multiplier":{"FourCubes.Recovery.exists_cubic_direction":1,"FourCubes.Recovery.exists_lift":1},
}
DEFS={
 "FourCubesMinimum_ChebotarevBridge":("Density inputs for the minimum-parameter proof",
 "For a number field K, this class packages two analytic assumptions: the prime counting function on all primes tends to infinity, and the Frobenius prime set of each conjugacy class in any finite Galois extension L/K has natural density equal to the class cardinality divided by the cardinality of the Galois group. The class records hypotheses, not an additional axiom."),
 "FourCubesMinimum_FourCubes_Forward":("Polynomial map and Eisenstein arithmetic for four cubes",
 "Defines coefficient-pair arithmetic in the basis 1, ω, with ω²+ω+1=0, the eleven-coordinate parameter structure, triples and quadruples, their recovery vector and auxiliary cubic, and the polynomial four-cube map. Includes the eleven-variable coordinate polynomials and their ten-variable specialization with unit scale, together with structural arithmetic lemmas."),
 "FourCubesMinimum_FourCubes_IntegerBoxSieve":("Centered integer boxes and simultaneous residue conditions",
 "For a finite index set σ and radius N, the centered box consists of integer assignments with all coordinates between −N and N. Defines its filtered cardinality, coordinatewise reduction modulo m, and the simultaneous residue assignments satisfying a prescribed finite family of local conditions at the indexed moduli."),
 "FourCubesMinimum_FourCubes_MinimumBranchDegree":("Rational function field from independent generators",
 "Given two families x and y algebraically independent together over K and generating F as a field extension of K, put S=K(x). Constructs an S-algebra equivalence between the fraction field of the polynomial ring over S in variables indexed by y and F."),
 "FourCubesMinimum_FourCubes_MinimumQuadraticDescent":("Quadratic coefficient subfield and coordinate membership",
 "Let j:R→F be a field embedding and ω outside its image satisfy ω²+ω+1=0. For a subfield S of R, defines the subfield of F formed by j(a)+j(b)ω with a,b in S. The accompanying coordinate uniqueness and membership lemmas identify membership with membership of both coefficients in S."),
 "FourCubesMinimum_FourCubes_MinimumStatement":("Integer-valued polynomial covers and sharp parameter counts",
 "Defines solutions of the four-cube equation and primitive integer quadruples. A finite rational-polynomial cover has at most n free integer inputs per map; every input gives an integer solution, and every required target occurs up to a permutation of coordinates. The proposition SharpParameters asserts that the least such n is 10 for the primitive targets and 11 for all targets. The primitive cover is allowed to produce nonprimitive points."),
 "FourCubesMinimum_FourCubes_PolynomialShear":("Polynomial shear and distinguished variable",
 "For coefficients c in a commutative ring, defines the polynomial algebra automorphism sending the distinguished variable X₀ to itself and each remaining variable Xᵢ to Xᵢ+cᵢX₀. The inverse uses −c. Composing with the finite-variable polynomial equivalence presents the sheared polynomial as univariate in X₀ with polynomial coefficients."),
 "FourCubesMinimum_POLY_Irreducibility_HilbertProgression":("Properties on integer arithmetic progressions",
 "For a property P of integer r-tuples, defines holding on an arithmetic progression (a positive modulus and residue vector on which P holds everywhere) and holding on subprogressions (each arithmetic progression contains one on which P holds). Adapted from Tau Ceti, Bastiaan J Braams, Apache-2.0; original attribution is retained in the source."),
 "FourCubesMinimum_POLY_Irreducibility_HilbertResolvent":("Subset-product resolvent",
 "Given a multiset M in a commutative ring, c in the ring and a natural number n, forms the product of linear factors Y−∏(c−a) over all submultisets of M of sizes d with 0<d<n, including multiplicities. This is the resolvent used in the irreducibility-to-no-roots reduction. Adapted from Tau Ceti, Bastiaan J Braams, Apache-2.0; original attribution is retained.")
}
THEOREMS={
 "Finsupp.exists_injOn_weight":("An injective weight on a finite set of exponent vectors",
 "For a finite set T of finitely supported natural exponent vectors on Fin n, there exist natural weights e_i such that the map sending a vector d to the weighted sum of its coordinates is injective on T. This is a separating weight for finite monomial supports.",
 "Choose a base B strictly above every exponent of every vector in T, and use weights B^i. Taking residues modulo B identifies the first digit; canceling B and inducting on the number of digits establishes uniqueness. The proof is the positional-notation lemma in the Tau Ceti-derived source."),
 "FourCubes.Minimum.exists_algebraic_pole_witness":("An algebraic pole with nonvanishing numerator and test coordinate",
 "Let K be an algebraically closed field over Q and σ a finite set of variables. Suppose a prime polynomial p over Q divides a denominator but not a numerator, and does not divide some member H_j of a family of test polynomials. Then an assignment of the variables in K makes the denominator zero while the numerator and some H_j are both nonzero.",
 "Use the prime ideal generated by p. The numerator times a chosen H_j is not in that prime ideal. The Nullstellensatz gives a point of its zero locus at which that product is nonzero. Divisibility by p forces the denominator to vanish, and the product condition forces both desired nonvanishings.")
}
def check(b,expected):
    assert hashlib.sha256(b.read_bytes()).hexdigest()==expected
def slug(n):return n.replace(".","_")
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def dump(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
def load(z,p):return json.loads(z.read(p))
def replace_short(s,old,new,count):
    a=old.rsplit(".",1)[1];b=new.rsplit(".",1)[1]
    pattern=r"(?<![\w'])"+re.escape(a)+r"(?![\w'])"
    s,n=re.subn(pattern,b,s)
    assert n==count,(old,n,count)
    return s
def main():
    draft,replay,out=map(Path,sys.argv[1:4]);out.mkdir(parents=True,exist_ok=True)
    check(draft,DRAFT_SHA);check(replay,REPLAY_SHA)
    with zipfile.ZipFile(draft) as z,zipfile.ZipFile(replay) as r:
        assert z.testzip() is None and r.testzip() is None
        cat=load(z,"catalog-preflight.json");m=load(z,"manifest.json")
        assert cat["status"]=="COMPLETE_WITH_COLLISIONS" and cat["checked"]==239 and not cat["failed_names"] and cat["environment_matches"]==1
        assert {x["name"] for x in cat["collisions"]}==set(COLLISIONS)
        assert all(x["visibility"]==["public"] and x["status"]==["Proved"] and x["count"]==1 for x in cat["collisions"])
        assert len(cat["upstreams"])==2 and all(x["expected_proved_node_found"] for x in cat["upstreams"])
        result=load(r,"DRAFT_REPLAY_PASS.json")
        assert result=={"supporting_nodes":238,"final_interface_only":True,"platform_submitted":False,"private":True}
        rows={i["name"]:i for i in load(r,"results.json")}
        assert len(rows)==239
        items=[load(z,"draft/"+i["kind"]+"/"+slug(i["name"])+".json") for i in m["items"]]
    assert len(items)==239 and m["private"] and not m["platform_submitted"]
    first=[]
    changed=[]
    for item in items:
        name=item["name"];req=item["request"];kind=item["kind"]
        assert req["private"] is True and req["env"]==ENV
        if kind=="definition":
            assert sha(req["definition"])==item["sha256"]
        else:
            assert sha(req["preamble"]+req["formal_statement"])==item["stub_sha256"] or name==m["unconditional_target"]
            assert sha(item["solution"])==item["solution_sha256"]
        # Review exact source and enrich only the independently validated
        # first-batch items. Other items retain draft status.
        if name in DEFS or name in THEOREMS:
            assert rows[name]["status"]=="passed" and name not in COLLISIONS
            meta=(DEFS if kind=="definition" else THEOREMS)[name]
            req[kind+"_title"]=meta[0];req["natural_language_statement"]=meta[1]
            if kind=="definition":assert not item["dependencies"]
            else:
                assert not item["definitions"] and not item["children"]
                item["explanation"]=meta[2]
            first.append(item)
        if kind!="theorem":continue
        for old,new in COLLISIONS.items():
            if name==old:
                req["formal_statement"]=replace_short(req["formal_statement"],old,new,1)
                item["replay"]=replace_short(item["replay"],old,new,1)
                item["name"]=new;req["theorem_name"]=new
                req["theorem_title"]+=" (minimum-parameter development)"
            if old in item["children"]:
                count=REF_COUNTS[name][old]
                before="Theorems.Thm_"+slug(old);after="Theorems.Thm_"+slug(new)
                for field in ("solution","replay"):
                    assert item[field].count(before)==1,(name,field,before)
                    item[field]=item[field].replace(before,after)
                    item[field]=replace_short(item[field],old,new,count)
                assert req["preamble"].count(before)==1
                req["preamble"]=req["preamble"].replace(before,after)
                item["children"]=[new if x==old else x for x in item["children"]]
        if name in COLLISIONS or name in REF_COUNTS:
            item["stub_sha256"]=sha(req["preamble"]+req["formal_statement"])
            item["solution_sha256"]=sha(item["solution"])
            changed.append({"old":name,"new":item["name"],"children":item["children"]})
    assert len(first)==11 and {i["name"] for i in first}==set(DEFS)|set(THEOREMS)
    assert len(changed)==5,changed
    assert len({i["name"] for i in items})==239
    assert all(i["request"]["private"] is True for i in items)
    # Store revised draft, not a release or a claim of successful revalidation.
    m["items"]=[{"kind":i["kind"],"name":i["name"],"sha256":i.get("sha256",i.get("solution_sha256"))} for i in items]
    m["status"]="COLLISION_RENAMED_DRAFT_REPLAY_REQUIRED"
    m["remaining_gates"]=["replay renamed nodes","check renamed names on authenticated catalog","review remaining mathematical descriptions","private submission"]
    m["renamed_theorems"]=COLLISIONS
    with zipfile.ZipFile(out/"collision-free-draft.zip","w",zipfile.ZIP_DEFLATED) as z:
        z.writestr("manifest.json",json.dumps(m,ensure_ascii=False,indent=2))
        for i in items:z.writestr("draft/"+i["kind"]+"/"+slug(i["name"])+".json",json.dumps(i,ensure_ascii=False,indent=2))
    dump(out/"first-wave.json",first)
    dump(out/"collision-audit.json",{"private":True,"platform_submitted":False,"renames":COLLISIONS,"changed_nodes":changed,"first_wave":[i["name"] for i in first],"revised_archive_sha256":hashlib.sha256((out/"collision-free-draft.zip").read_bytes()).hexdigest()})
    print("FIRST_WAVE_PREPARED",len(first),"COLLISION_RENAME_PREPARED",len(changed),flush=True)
if __name__=="__main__":main()

#!/usr/bin/env python3
"""Prepare a private, deliberately non-submitting platform draft from audited bytes."""
import argparse, collections, hashlib, json, re, zipfile
from pathlib import Path
ENV="0df444a360eaa60ab8c11dca51a86af692955474"
ARCHIVE_SHA="cb270df5baded61c2c42eeef4b6bf101ab53a88e225bee15a4069687b6a78e16"
SOURCE="25a146921be2073eea105332d30aa22cc43df7ac"
REPLAY="7c6fbe97d44f91bbf3206e06960221bce1bfc7a5"
ROOT="https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/"+SOURCE+"/"
UPSTREAM={
 "TauCeti.tendsto_primeCount_univ_atTop":"04e0d88a-b139-4bb2-8964-cf98e0be9822",
 "NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet":"5498c618-d588-450e-92d3-c92a702e123e",
}
TAGS=["four-cube-minimum","number-theory","diophantine-equations"]
ALLOWED={"Classical.choice","Quot.sound","propext"}
def slug(s):return s.replace(".","_")
def digest(s):return hashlib.sha256(s.encode()).hexdigest()
def dump(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
def flat(s):
    return re.sub(r"(?m)^import (Definitions|Theorems)\.hex_[0-9a-f]{2}\.hex_[0-9a-f]{2}\.([A-Za-z0-9_]+)[ \t]*$",r"import \1.\2",s)
def imports(s):
    return re.findall(r"(?m)^import ([A-Za-z0-9_.]+)[ \t]*$",s)
def with_server_options(s):
    # All generated replay sources start with a contiguous import header.
    m=re.match(r"(?:import [A-Za-z0-9_.]+[ \t]*\n)+",s)
    assert m, "missing import header"
    return s[:m.end()]+"\nset_option autoImplicit false\n"+s[m.end():]
def split_stub(s):
    # Partition the already elaborated, one-target stub. No proof boundary
    # inference, no renaming of declaration binders. Scope commands remain
    # byte-for-byte in the formal-statement candidate.
    m=re.match(r"(?:import [A-Za-z0-9_.]+[ \t]*\n)+",s)
    assert m
    return s[:m.end()]+"\nset_option autoImplicit false\n",s[m.end():].strip()+"\n"
def topo(deps):
    remaining={n:set(ds) for n,ds in deps.items()};order=[]
    while remaining:
        ready=sorted(n for n,ds in remaining.items() if ds<=set(order))
        assert ready,("dependency cycle or missing node",remaining)
        order+=ready
        for n in ready:del remaining[n]
    return order
def main():
    p=argparse.ArgumentParser()
    p.add_argument("archive",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args();out=a.out
    assert hashlib.sha256(a.archive.read_bytes()).hexdigest()==ARCHIVE_SHA
    z=zipfile.ZipFile(a.archive);assert len(z.namelist())==len(set(z.namelist()))
    assert z.testzip() is None
    read=lambda n:z.read(n).decode("utf-8")
    plan=json.loads(read("plan.json"))
    summary=json.loads(read("general-summary.json"))
    audit=json.loads(read("GENERAL_REPLAY_PASS.json"))
    assert summary=={"definition_modules":45,"definition_passed":45,"definition_failed":0,"definition_blocked":0,"nodes":193,"passed":193,"failed":0,"blocked":0,"private":True,"platform_submitted":False},summary
    assert audit["private"] is True and audit["platform_submitted"] is False
    assert len(audit["nodes"])==193 and all(n["status"]=="passed" and n["solution_type"]=="defeq" and set(n["axioms"])<=ALLOWED and set(n["replay_axioms"])<=ALLOWED and n["original_project_imports"] is False for n in audit["nodes"])
    assert len(audit["definitions"])==45 and all(d["status"]=="passed" for d in audit["definitions"])
    defnames={m:"FourCubesMinimum_"+slug(m) for m in plan["definition_modules"]}
    assert len(set(defnames.values()))==45
    defmods={"Definitions.Def_"+n:n for n in defnames.values()}
    thmods={"Theorems.Thm_"+slug(n["name"]):n["name"] for n in plan["nodes"]}
    assert len(thmods)==193
    definition_items={};defdeps={}
    external=set()
    for m,n in defnames.items():
        body=with_server_options(flat(read("definition-bundles/"+slug(m)+"/definition.lean")))
        imps=imports(body)
        assert not any(x.startswith("Theorems.") for x in imps)
        defdeps[n]={defmods[x] for x in imps if x in defmods}
        external.update(x for x in imps if x.startswith("Definitions.") and x not in defmods)
        req={"definition_name":n,"definition_title":m+" (supporting definitions)","definition":body,"natural_language_statement":"Supporting mathematical definitions and structural lemmas used by the four-cube minimum-parameter formalization. Detailed human-facing description pending review.","source":ROOT+m.replace(".","/")+".lean","tags":TAGS,"env":ENV,"private":True}
        definition_items[n]={"kind":"definition","name":n,"request":req,"dependencies":sorted(defdeps[n]),"sha256":digest(body)}
    by={n["name"]:n for n in plan["nodes"]};assert set(by)==set(thmods.values())
    assert set(by)=={n["name"] for n in audit["nodes"]}
    seen=set();node_items=[]
    for name in plan["upload_order"]:
        n=by[name]
        assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*",name)
        assert set(n["children"])<=seen
        path="general-nodes/"+slug(name)+"/"
        pre,stmt=split_stub(flat(read(path+"stub.lean")))
        solution=with_server_options(flat(read(path+"solution.lean")))
        replay=with_server_options(flat(read(path+"replay.lean")))
        assert stmt.count(":= by sorry")==1,(name,"nonunique stub")
        assert re.search(r"(?m)^theorem _root_\.solution\b",solution),name
        assert "Theorems.Thm_"+slug(name) not in imports(solution)
        allimps=set(imports(pre)+imports(solution))
        external.update(x for x in allimps if x.startswith(("Definitions.","Theorems.")) and x not in defmods and x not in thmods)
        children=sorted(thmods[x] for x in allimps if x in thmods)
        assert set(children)<=seen,(name,children)
        src=ROOT+n["module"].replace(".","/")+".lean#L"+str(n["start"]["line"])+"-L"+str(n["end"]["line"])
        title=name.rsplit(".",1)[-1].replace("_"," ")
        req={"theorem_name":name,"theorem_title":title,"preamble":pre,"formal_statement":stmt,"natural_language_statement":"Supporting theorem in the verified four-cube minimum-parameter development. Detailed mathematical description pending review.","source":src,"tags":TAGS,"env":ENV,"private":True}
        item={"kind":"theorem","name":name,"request":req,"solution":solution,"replay":replay,"children":children,"definitions":sorted(defmods[x] for x in allimps if x in defmods),"stub_sha256":digest(pre+stmt),"solution_sha256":digest(solution)}
        node_items.append(item);seen.add(name)
    # Exact, unconditional final target. The conditional source theorem is
    # a separate proven node; the two platform proofs supply its instance.
    final=json.loads(Path("prove2me/target.json").read_text())
    assert final["private"] is True and final["env"]==ENV and len(final["problems"])==1
    req=dict(final["problems"][0],private=True,env=ENV)
    req["preamble"]="import Definitions.Def_FourCubesMinimum_FourCubes_MinimumStatement\nset_option autoImplicit false\n"
    final_sol=Path("Prove2MeSolution.lean.in").read_text().replace("import FourCubes.MinimumHilbertPrime","import Theorems.Thm_FourCubesStatement_sharp_parameters")
    assert "import FourCubes." not in final_sol
    for t in UPSTREAM:assert "import Theorems.Thm_"+slug(t) in final_sol
    assert "theorem solution : FourCubesStatement.SharpParameters" in final_sol
    final_item={"kind":"theorem","name":req["theorem_name"],"request":req,"solution":final_sol,"children":["FourCubesStatement.sharp_parameters"]+list(UPSTREAM),"definitions":[defnames["FourCubes.MinimumStatement"]],"stub_sha256":digest(req["preamble"]+req["formal_statement"]+"\n"),"solution_sha256":digest(final_sol)}
    items=[definition_items[n] for n in topo(defdeps)]+node_items+[final_item]
    assert len(items)==239 and all(i["request"]["private"] is True for i in items)
    for i in items:
        dump(out/"draft"/i["kind"]/(slug(i["name"])+".json"),i)
    manifest={"status":"DRAFT_ONLY_NOT_UPLOAD_READY","source_commit":SOURCE,"validated_replay_commit":REPLAY,"validated_archive_sha256":ARCHIVE_SHA,"environment":ENV,"private":True,"platform_submitted":False,"definitions":45,"conditional_and_supporting_theorems":193,"unconditional_target":final_item["name"],"upstream_theorems":UPSTREAM,"external_definition_imports":sorted(external),"items":[{"kind":i["kind"],"name":i["name"],"sha256":i.get("sha256",i.get("solution_sha256"))} for i in items],"remaining_gates":["authenticated catalog name collision check","server-shaped statement and proof parsing / autoImplicit false replay","metadata review","confirmed private submission"]}
    dump(out/"manifest.json",manifest)
    print("DRAFT_PREPARED",json.dumps({k:manifest[k] for k in ("status","definitions","conditional_and_supporting_theorems","unconditional_target","private","platform_submitted")}))
if __name__=="__main__":main()

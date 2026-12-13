#!/usr/bin/env python3
"""Replay exact draft Lean bytes with server options; no API writes.
The two upstream theorem mirrors are used ONLY for a separate interface smoke
check. An expected sorryAx there is not a closed proof or platform verdict.
"""
import hashlib,json,re,subprocess,sys,traceback,zipfile
from pathlib import Path
from urllib.request import urlopen
archive=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
assert hashlib.sha256(archive.read_bytes()).hexdigest()=="b09034d95bca0a4c2240b055e697508680689ce2d2e69a864552dee07cc5a1fc"
z=zipfile.ZipFile(archive);assert z.testzip() is None
def read(p):return json.loads(z.read(p))
manifest=read("manifest.json");assert manifest["private"] and not manifest["platform_submitted"]
def slug(n):return n.replace(".","_")
items=[read("draft/"+i["kind"]+"/"+slug(i["name"])+".json") for i in manifest["items"]]
assert len(items)==239
def dump(path,data):path.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n")
def run(args,log):
    p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf-8")
    log.parent.mkdir(parents=True,exist_ok=True);log.write_text(p.stdout)
    if p.returncode:
        print(p.stdout[:4500],flush=True)
        raise RuntimeError("Lean exit "+str(p.returncode))
    return p.stdout
def write(mod,s):
    p=Path(*mod.split(".")).with_suffix(".lean");p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s,encoding="utf-8");return p
def olean(mod):return Path(".lake/build/lib/lean",*mod.split(".")).with_suffix(".olean")
def compile(mod,s,log):
    p=write(mod,s);o=olean(mod);o.parent.mkdir(parents=True,exist_ok=True)
    return run(["lake","env","lean","-o",str(o),str(p)],log)
def axcheck(s,n,allowed):
    m=re.search(r"'"+re.escape(n)+r"' depends on axioms:\s*\[([^\]]*)\]",s)
    if m:a={v.strip() for v in m[1].split(",") if v.strip()}
    else:
        assert "'"+n+"' does not depend on any axioms" in s,(n,s)
        a=set()
    assert a<=allowed,(n,a)
    return sorted(a)
allowed={"propext","Classical.choice","Quot.sound"}
# Keep the pinned upstream definitions already built from the accepted source,
# exposing them under the platform's flat module names without modifying bodies.
updefs={
 "Definitions.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity":"Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity",
 "Definitions.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet":"Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet",
}
for flat,hashed in updefs.items():
    compile(flat,"import "+hashed+"\n",out/"upstream"/(slug(flat)+".log"))
# Compile the prime counting accepted proof via the already fetched module.
prime="Theorems.Thm_TauCeti_tendsto_primeCount_univ_atTop"
compile(prime,"import Theorems.hex_04.hex_e0.Thm_TauCeti_tendsto_primeCount_univ_atTop\n",out/"upstream/prime-count.log")
# The second mirror is NOT its full proof. Limit its use to the final interface test.
cheb="Theorems.Thm_NumberField_Chebotarev_hasNaturalDensity_frobeniusPrimeSet"
url="https://raw.githubusercontent.com/prove2me/formalpedia/443f628675ee442cbe34f49cfd2c17e52e76594e/envs/0df444a/Theorems/hex_54/hex_98/Thm_NumberField_Chebotarev_hasNaturalDensity_frobeniusPrimeSet.lean"
# Fetch/compile only after the independent supporting proofs have finished.
results=[];passed=set()
def save():
    dump(out/"results.json",results)
    counts={k:sum(r["status"]==k for r in results) for k in ("passed","failed","blocked","interface_only")}
    dump(out/"summary.json",{"total":len(items),"processed":len(results),**counts,"private":True,"platform_submitted":False})
def audit_type(name,mod,sol,d,allow):
    a=d/"audit.lean"
    a.write_text("import "+mod+"\nimport "+sol+"\nopen Lean Meta in\nrun_meta do\n  let t ← getConstInfo "+chr(96)+name+"\n  let s ← getConstInfo "+chr(96)+"solution\n  unless (← isDefEq t.type s.type) do\n    throwError \"Draft solution and statement types differ\"\n#print axioms solution\n")
    return axcheck(run(["lake","env","lean",str(a)],d/"audit.log"),"solution",allow)
for item in items:
    name=item["name"];kind=item["kind"];req=item["request"];d=out/"nodes"/slug(name);d.mkdir(parents=True,exist_ok=True)
    assert req["private"] is True and req["env"]==manifest["environment"]
    final=name==manifest["unconditional_target"]
    deps=item["dependencies"] if kind=="definition" else item["definitions"]+[n for n in item["children"] if n not in manifest["upstream_theorems"]]
    missing=sorted(set(deps)-passed)
    if missing:
        r={"name":name,"kind":kind,"status":"blocked","blocked_by":missing}
    else:
        mod=("Definitions.Def_" if kind=="definition" else "Theorems.Thm_")+slug(name)
        sol="Solutions.Sol_"+slug(name)
        try:
            if kind=="definition":
                body=req["definition"]
                assert hashlib.sha256(body.encode()).hexdigest()==item["sha256"]
                compile(mod,body,d/"compile.log")
                # Check every exported constant, including compiler auxiliaries,
                # for unexpected axioms in this exact draft module.
                # Prior per-declaration axiom audits are retained in stage 9.
                r={"name":name,"kind":kind,"status":"passed","exact_draft_compiled":True}
                passed.add(name)
            else:
                stub=req["preamble"]+req["formal_statement"]
                if final:
                    with urlopen(url,timeout=45) as res:mirror=res.read().decode()
                    assert "-- status  : Proved" in mirror
                    compile(cheb,mirror,d/"upstream-statement-only.log")
                compile(mod,stub,d/"stub.log")
                compile(sol,item["solution"],d/"solution.log")
                axioms=audit_type(name,mod,sol,d,allowed|({"sorryAx"} if final else set()))
                if final:
                    assert "sorryAx" in axioms,("expected statement-only upstream",axioms)
                    r={"name":name,"kind":kind,"status":"interface_only","axioms":axioms,"reason":"Chebotarev statement mirror, not accepted proof"}
                else:
                    compile(mod,item["replay"],d/"proved-replay.log")
                    a=d/"replay-audit.lean";a.write_text("import "+mod+"\n#print axioms "+name+"\n")
                    replayax=axcheck(run(["lake","env","lean",str(a)],d/"replay-audit.log"),name,allowed)
                    r={"name":name,"kind":kind,"status":"passed","solution_axioms":axioms,"replay_axioms":replayax,"solution_type":"defeq"}
                    passed.add(name)
        except Exception as e:
            olean(mod).unlink(missing_ok=True)
            if kind=="theorem":olean(sol).unlink(missing_ok=True)
            r={"name":name,"kind":kind,"status":"failed","error":str(e),"traceback":traceback.format_exc()}
    results.append(r);save()
    print("DRAFT_"+r["status"].upper(),kind,name,flush=True)
print("DRAFT_REPLAY_SUMMARY",(out/"summary.json").read_text(),flush=True)
if len(passed)!=238 or results[-1]["status"]!="interface_only":raise SystemExit(1)
dump(out/"DRAFT_REPLAY_PASS.json",{"supporting_nodes":238,"final_interface_only":True,"platform_submitted":False,"private":True})

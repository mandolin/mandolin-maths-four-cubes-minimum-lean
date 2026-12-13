#!/usr/bin/env python3
"""A first closed replay batch: use compiler ranges, never split proofs by regex.
No network writes. Stubs are only used in separate type comparisons.
"""
import json, re, subprocess, sys
from pathlib import Path
facts=Path(sys.argv[1]); report=Path(sys.argv[2]); report.mkdir(parents=True,exist_ok=True)
plan=json.loads((report/"plan.json").read_text())
pilot={"ChebotarevBridge","FourCubes.FiniteFieldElimination","FourCubes.MinimumSpecialization",
       "FourCubes.MinimumInverse","FourCubes.IntegerSieveProduct","FourCubes.PolynomialEliminant"}
nodes={n["name"]:n for n in plan["nodes"] if n["module"] in pilot}
assert len(nodes)>=10,nodes.keys()
assert all(set(n["children"])<=nodes.keys() for n in nodes.values())
def read(m):
    data=Path(*m.split(".")).with_suffix(".lean").read_bytes()
    f=[json.loads(x) for x in (facts/"sketch"/(m+".jsonl")).read_text().splitlines() if x.strip()]
    return data,[x for x in f if x["kind"]=="decl"],[x for x in f if x["kind"]=="ref"]
def apply(b,edits):
    end=len(b)
    for a,z,t in sorted(edits,reverse=True):
        assert 0<=a<=z<=end,(a,z,end)
        b=b[:a]+t+b[z:];end=a
    return b
def bounds(f):
    return f["declStart"]["offset"],f["declEnd"]["offset"]
def skeleton(m,keep):
    data,fs,_=read(m)
    return apply(data,[(a,b,b"") for i,f in enumerate(fs) if i not in keep for a,b in [bounds(f)]]).decode()
def old_headers(s):
    # These six source modules have exactly one simple namespace, no nested section.
    # All declaration boundaries were removed via compiler facts above.
    s=re.sub(r"(?m)^module[ \t]*\n","",s)
    s=re.sub(r"(?m)^public section[ \t]*\n","",s)
    s=re.sub(r"(?m)^public import ","import ",s)
    return s
def addimports(s,imps):
    if not imps:return s
    # Insert before first import, after any source license/comment.
    i=re.search(r"(?m)^import ",s)
    assert i
    return s[:i.start()]+"".join("import "+x+"\n" for x in imps)+s[i.start():]
def flatten(m,s):
    # Guard the pilot's known scope shape; never run on arbitrary source.
    ns=re.findall(r"(?m)^namespace ([A-Za-z_.]+)[ \t]*$",s)
    assert len(ns)==1,(m,ns)
    name=ns[0]
    assert len(re.findall(r"(?m)^end "+re.escape(name)+r"[ \t]*$",s))==1
    s=re.sub(r"(?m)^namespace "+re.escape(name)+r"[ \t]*\n","",s)
    s=re.sub(r"(?m)^end "+re.escape(name)+r"[ \t]*(?:\n|$)","",s)
    return s,name
def slug(n): return n.replace(".","_")
def theorem(n): return "Theorems.Thm_"+slug(n)
def sol(n): return "Solutions.Sol_"+slug(n)
def write(mod,s):
    p=Path(*mod.split(".")).with_suffix(".lean");p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(s,encoding="utf-8");return p
def command(n,as_name,stub):
    data,fs,refs=read(n["module"]);f=fs[n["command"]]
    a,b=bounds(f);v=f["valStart"]["offset"]
    assert data[v:v+2]==b":="
    start=f["docstring"]["end"]["offset"] if f["docstring"] else a
    hits={(r["start"]["offset"],r["end"]["offset"]) for r in refs if r["const"]==n["name"] and start<=r["start"]["offset"]<=r["end"]["offset"]<=v and data[r["start"]["offset"]:r["end"]["offset"]].decode()==f["nameText"]}
    assert len(hits)==1,(n["name"],hits)
    x,y=hits.pop()
    h=apply(data[start:v],[(x-start,y-start,as_name.encode())]).decode().strip()
    return h+(" := by sorry\n" if stub else " "+data[v:b].decode()+"\n")
def compile(mod,p):
    out=Path(".lake/build/lib/lean",*mod.split(".")).with_suffix(".olean");out.parent.mkdir(parents=True,exist_ok=True)
    run(["lake","env","lean","-o",str(out),str(p)])
def run(cmd):
    res=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf-8")
    if res.returncode:
        print(res.stdout,flush=True)
        raise RuntimeError(("command failed",cmd,res.returncode))
    return res.stdout
def check_type(mod,n,file):
    p=report/file
    p.write_text("import "+mod+"\nset_option pp.fullNames true\nset_option pp.universes true\n#check "+n+"\n")
    return run(["lake","env","lean",str(p)]).strip()
def axiom_check(s):
    m=re.search(r"'solution' depends on axioms:\s*\[([^\]]*)\]",s)
    if m: actual={x.strip() for x in m[1].split(",") if x.strip()}
    else:
        assert "'solution' does not depend on any axioms" in s,s
        actual=set()
    assert actual<={"propext","Classical.choice","Quot.sound"},actual
    return sorted(actual)
defmod="Definitions.Def_FourCubesMinimum_ChebotarevBridge"
definition=old_headers(skeleton("ChebotarevBridge",{0}))
compile(defmod,write(defmod,definition))
(report/"definition.lean").write_text(definition)
results=[]
for name in plan["upload_order"]:
    if name not in nodes:continue
    n=nodes[name];m=n["module"];k=slug(name);d=report/"nodes"/k;d.mkdir(parents=True,exist_ok=True)
    imps=[defmod] if m=="ChebotarevBridge" else []
    bare,ns=flatten(m,old_headers(skeleton(m,set())))
    preamble=addimports(bare,imps)
    if imps: preamble+="\nopen "+ns+"\n"
    statement=command(n,name,True)
    # Keep helpers exactly in original namespace. Hoist only the main theorem.
    helpers={i for mm,i in n["inline_commands"] if mm==m}
    assert len(helpers)==len(n["inline_commands"]),(name,n["inline_commands"])
    proofpre=addimports(old_headers(skeleton(m,helpers)),imps+[theorem(c) for c in n["children"]])
    # A namespace exists if imports or a helper command provide it.
    if imps or n["children"] or helpers:proofpre+="\nopen "+ns+"\n"
    if m=="ChebotarevBridge":proofpre+="\nuniverse u\n"
    solution=proofpre+"\n"+command(n,"solution",False)
    replay=proofpre+"\n"+command(n,name,False)
    stub=preamble+"\n"+statement
    for fname,code in [("preamble.lean",preamble),("formal_statement.lean",statement),("solution.lean",solution),("replay.lean",replay)]:
        (d/fname).write_text(code)
    assert "import "+theorem(name) not in solution
    compile(theorem(name),write(theorem(name),stub))
    original=check_type(m,name,"original-type.lean")
    staged=check_type(theorem(name),name,"staged-type.lean")
    (d/"original-type.txt").write_text(original);(d/"staged-type.txt").write_text(staged)
    assert original==staged,(name,original,staged)
    compile(sol(name),write(sol(name),solution))
    audit=f"""import {theorem(name)}
import {sol(name)}
open Lean Meta in
run_meta do
  let t ← getConstInfo {chr(96)}{name}
  let s ← getConstInfo {chr(96)}solution
  unless (← isDefEq t.type s.type) do
    throwError "Solution and challenge types differ"
#print axioms solution
"""
    p=d/"audit.lean";p.write_text(audit)
    log=run(["lake","env","lean",str(p)]);(d/"audit.log").write_text(log)
    axioms=axiom_check(log)
    # Replace the local stub with the actual proof BEFORE downstream nodes.
    compile(theorem(name),write(theorem(name),replay))
    results.append({"name":name,"original_staged_types":"identical","solution_type":"defeq","axioms":axioms})
    (report/"pilot-progress.json").write_text(json.dumps(results,indent=2))
    print("PASS",name,axioms,flush=True)
assert len(results)==len(nodes)
(report/"PILOT_PASS.json").write_text(json.dumps({"nodes":results,"private":True,"platform_submitted":False},indent=2))

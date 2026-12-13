#!/usr/bin/env python3
"""Load only pinned, audited evidence; prepare exact ready nodes and a direct proof."""
import hashlib,io,json,re,sys,zipfile
from pathlib import Path
from minimum_resume import require
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
pins={
"16695631607":"6244d9369b59d076fccb4d943780f0f915a4e7b49af5a1394f4e945a897da1ff",
"16697397238":"af69703aab130e3d29d9a11cacf0835117ff0cb4a89ba072df4ef9a4131d83ff",
"16699915636":"868bfae519030f97690df689d6a38e3bd80f82ea11fa16aa78756c903d849d50",
"16698630961":"845773ba40a1d7b4ecd7a7e9e77f4a6e2bb2c3fdc948c28c9c722afcc7539cfb"}
def digest(s):return hashlib.sha256(s).hexdigest()
def dump(p,obj):p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
def read(z,p):return json.loads(z.read(p))
for id,sha in pins.items():require(digest(Path(id+".zip").read_bytes())==sha,"Archive digest mismatch: "+id)
with zipfile.ZipFile("16695631607.zip") as a,zipfile.ZipFile("16697397238.zip") as b,zipfile.ZipFile("16699915636.zip") as c,zipfile.ZipFile("16698630961.zip") as r:
    first,second,third=read(a,"first-wave.json"),read(b,"second-wave.json"),read(c,"third-wave.json")
    old=first+second+third
    status=read(c,"status.json")
    require(status["private"] and not status["public_release"],"Private evidence only")
    done=set(status["completed"]);require(len(done)==63 and len(old)==72,"Unexpected ledger")
    require(read(r,"DRAFT_REPLAY_PASS.json")=={"supporting_nodes":238,"final_interface_only":True,"platform_submitted":False,"private":True},"Replay not passed")
    rows={i["name"]:i for i in read(r,"results.json")}
    raw=a.read("collision-free-draft.zip");require(digest(raw)=="8713a7639fa70cc111aaf4fc4bce8c12dc348919de522e2cc2c39b8c1ad2ffa2","Draft digest mismatch")
    with zipfile.ZipFile(io.BytesIO(raw)) as d:
        m=read(d,"manifest.json");items=[read(d,"draft/"+i["kind"]+"/"+i["name"].replace(".","_")+".json") for i in m["items"]]
by={i["name"]:i for i in items}
prev={i["name"]:i for i in old}
target="FourCubes.Minimum.pole_residue_of_integral_generator"
child="FourCubes.Minimum.schur_nonunit_quotient"
require(status["current"]["name"]==target and status["current"]["status"]=="SKETCH_ACCEPTED" and child in done,"Unexpected failed node")
meta=json.loads(Path("prove2me/parallel_ready_metadata.json").read_text())
wanted=set(meta["definitions"])|set(meta["theorems"])
require(len(wanted)==16 and not wanted&set(prev),"Unexpected next metadata set")
batch=[]
for i in items:
    n=i["name"];k=i["kind"]
    if n in done or n==target:continue
    if n in prev:
        i=prev[n]
    elif n in wanted:
        fields=meta["definitions" if k=="definition" else "theorems"][n]
        i["request"][k+"_title"],i["request"]["natural_language_statement"]=fields[:2]
        if k=="theorem":i["explanation"]=fields[2]
    else:continue
    require(rows[n]["status"]=="passed",n+": no successful replay")
    require(i["request"]["private"] is True and i["request"]["env"]==m["environment"],"Private pinned environment required")
    deps=i["dependencies"] if k=="definition" else i["definitions"]+i["children"]
    require(set(deps)<=done|{j["name"] for j in batch},n+": missing dependencies")
    if k=="definition":
        require(digest(i["request"]["definition"].encode())==i["sha256"],"Definition digest mismatch")
    else:
        require(digest(i["solution"].encode())==i["solution_sha256"],"Solution digest mismatch")
        require(digest((i["request"]["preamble"]+i["request"]["formal_statement"]).encode())==i["stub_sha256"],"Statement digest mismatch")
    batch.append(i)
require(len(batch)==24 and {i["name"] for i in batch}==wanted|(set(prev)-done-{target}),"Batch selection mismatch")
prior=[prev[n] for n in status["completed"]]
p=prev[target];q=by[child]
require(p["children"]==[child] and not p["definitions"] and not q["children"] and not q["definitions"],"Unexpected proof dependencies")
require(digest(p["solution"].encode())==p["solution_sha256"],"Pole proof changed")
# Compile independent direct proof by joining the two already audited bodies.
def split(s):
    h=re.match(r"(?:import [^\n]+\n)+",s);require(h is not None,"Expected import header")
    return h[0].splitlines(),s[h.end():]
a,body=split(q["replay"]);b,rest=split(p["solution"])
dependency="import Theorems.Thm_"+child.replace(".","_")
require(b.count(dependency)==1,"Expected single Schur dependency")
require(body.count("theorem schur_nonunit_quotient ")==1,"Schur declaration boundary changed")
body=body.replace("theorem schur_nonunit_quotient ","private theorem schur_nonunit_quotient ",1)
direct="\n".join(sorted(set(a+b)-{dependency}))+"\n"+body+"\n"+rest
require("import Theorems." not in direct and "import Definitions." not in direct,"Direct proof unexpectedly imports platform nodes")
require(not re.search(r"\b(sorry|admit|sorryAx)\b",direct),"Proof hole")
p2=dict(p,solution=direct,solution_sha256=digest(direct.encode()),children=[],explanation=p["explanation"]+" The Schur quotient lemma is proved directly in this file, so the proof does not rely on a platform theorem import.")
# Compare the exact theorem signature independently: the original preamble's
# child import is unnecessary for its type and is omitted ONLY in the smoke stub.
stub=p["request"]["preamble"].replace(dependency+"\n","")+p["request"]["formal_statement"]
(out/"direct.lean").write_text(direct);(out/"statement.lean").write_text(stub)
dump(out/"prior.json",prior);dump(out/"batch.json",batch);dump(out/"repair.json",{"old":p,"new":p2,"child":prev[child]})
print("PREPARED",len(prior),len(batch),"direct repair candidate",flush=True)

#!/usr/bin/env python3
"""Build the next four dependency layers from immutable replay and server ledgers."""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from minimum_resume import require
from minimum_api import ENV
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
pins={
"16695631607":"6244d9369b59d076fccb4d943780f0f915a4e7b49af5a1394f4e945a897da1ff",
"16700356508":"4d8c8ce6a798d0d28455f5ef5c6b4b9533c1f9754062aaa01a5c79ff108031fd",
"16700491975":"2e81b7d69c5bb7280c4d47e08566fbaf6bcdf4a942c9063a8cefa370f641d6f1",
"16700347155":"1663358140f731d3cfcd970cf22668640b4cd2bd513d9d60e9c571c24c56b81b",
"16698630961":"845773ba40a1d7b4ecd7a7e9e77f4a6e2bb2c3fdc948c28c9c722afcc7539cfb"}
def digest(s):return hashlib.sha256(s).hexdigest()
def read(z,p):return json.loads(z.read(p))
def dump(p,obj):p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
for id,sha in pins.items():require(digest(Path(id+".zip").read_bytes())==sha,"Archive digest mismatch "+id)
with zipfile.ZipFile("16700356508.zip") as p,zipfile.ZipFile("16700491975.zip") as s,zipfile.ZipFile("16700347155.zip") as r:
    prior=read(p,"prior.json")+read(p,"batch.json")
    st=read(s,"status.json")
    require(st["status"]=="all-private-verified" and st["private"] and not st["public_release"] and not st["failed"] and not st["blocked"],"Parallel batch not verified")
    require(len(prior)==len(set(st["completed"]))==87 and {i["name"] for i in prior}==set(st["completed"]),"Prior ledger mismatch")
    repair=read(r,"repair-status.json")
    target="FourCubes.Minimum.pole_residue_of_integral_generator"
    require(repair["name"]==target and repair["status"]=="already-proved-after-resolution" and repair["private"] and not repair["public_release"] and repair["initial_target_status"]=="Proved" and repair["original_proof_status"]=="ACCEPTED" and repair["verify_status"]=="ACCEPTED","Pole theorem not proved")
    old=read(p,"repair.json")["old"]
    require(old["name"]==target and old["request"]["private"] is True,"Pole payload mismatch")
    prior.append(old)
done={i["name"] for i in prior};require(len(done)==88,"Prior count")
with zipfile.ZipFile("16695631607.zip") as a,zipfile.ZipFile("16698630961.zip") as r:
    raw=a.read("collision-free-draft.zip")
    require(digest(raw)=="8713a7639fa70cc111aaf4fc4bce8c12dc348919de522e2cc2c39b8c1ad2ffa2","Renamed draft digest mismatch")
    require(read(r,"DRAFT_REPLAY_PASS.json")=={"supporting_nodes":238,"final_interface_only":True,"platform_submitted":False,"private":True},"Renamed replay not passed")
    rows={i["name"]:i for i in read(r,"results.json")}
    with zipfile.ZipFile(io.BytesIO(raw)) as d:
        manifest=read(d,"manifest.json")
        items=[read(d,"draft/"+i["kind"]+"/"+i["name"].replace(".","_")+".json") for i in manifest["items"]]
require(len(items)==239 and manifest["private"] and manifest["environment"]==ENV,"Unexpected draft")
def deps(i):return set(i["dependencies"] if i["kind"]=="definition" else i["definitions"]+i["children"])
available=set(done);layers=[];remaining=[i for i in items if i["name"] not in done]
for _ in range(4):
    layer=[i for i in remaining if deps(i)<=available]
    layers.append([i["name"] for i in layer])
    available.update(i["name"] for i in layer)
    remaining=[i for i in remaining if i["name"] not in available]
require([len(l) for l in layers]==[24,12,13,10],"Unexpected dependency layers")
meta=json.loads(Path("prove2me/four_layer_metadata.json").read_text())
wanted=set(meta["definitions"])|set(meta["theorems"])
require(wanted==available-done and len(wanted)==59,"Metadata coverage mismatch")
batch=[];ready=set(done)
for i in items:
    name=i["name"];k=i["kind"];req=i["request"]
    if name not in wanted:continue
    require(rows[name]["status"]=="passed",name+": missing replay")
    require(req["private"] is True and req["env"]==ENV and deps(i)<=ready,"Private or dependency mismatch")
    f=meta["definitions" if k=="definition" else "theorems"][name]
    req[k+"_title"],req["natural_language_statement"]=f[:2]
    if k=="theorem":
        require(len(f)==3,"Missing explanation")
        i["explanation"]=f[2]
        require(digest(i["solution"].encode())==i["solution_sha256"] and digest((req["preamble"]+req["formal_statement"]).encode())==i["stub_sha256"],"Theorem bytes mismatch")
    else:require(digest(req["definition"].encode())==i["sha256"],"Definition bytes mismatch")
    batch.append(i);ready.add(name)
require(len(batch)==59 and {i["name"] for i in batch}==wanted,"Prepared batch mismatch")
dump(out/"prior.json",prior);dump(out/"batch.json",batch)
dump(out/"plan.json",{"private":True,"prior":88,"new":59,"layers":layers,"remaining_after_batch":92})
print("FOUR_LAYER_PREPARED",len(prior),len(batch),sum(i["kind"]=="definition" for i in batch),sum(i["kind"]=="theorem" for i in batch),flush=True)

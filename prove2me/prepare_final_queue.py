#!/usr/bin/env python3
"""Prepare every remaining node from the fully replayed, collision-adjusted draft."""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from minimum_resume import require
from minimum_api import ENV
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
pins={"16701416341":"6e07311abc36820f7daa4eef2250ff34510ccab5f1acc122e51f741a4b2573dd","16695631607":"6244d9369b59d076fccb4d943780f0f915a4e7b49af5a1394f4e945a897da1ff","16698630961":"845773ba40a1d7b4ecd7a7e9e77f4a6e2bb2c3fdc948c28c9c722afcc7539cfb"}
def digest(b):return hashlib.sha256(b).hexdigest()
def read(z,p):return json.loads(z.read(p))
def dump(p,obj):p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n")
for id,sha in pins.items():require(digest(Path(id+".zip").read_bytes())==sha,"Archive digest mismatch "+id)
with zipfile.ZipFile("16701416341.zip") as a,zipfile.ZipFile("16695631607.zip") as b,zipfile.ZipFile("16698630961.zip") as r:
    prior=read(a,"prepared/prior.json")+read(a,"prepared/batch.json")
    status=read(a,"submission/status.json")
    require(status["status"]=="all-private-verified" and status["private"] and not status["public_release"] and not status["failed"] and not status["blocked"] and not status.get("deferred"),"Prior nodes not verified")
    done={i["name"] for i in prior};require(len(prior)==len(done)==147 and done==set(status["completed"]),"Prior ledger mismatch")
    require(read(r,"DRAFT_REPLAY_PASS.json")=={"supporting_nodes":238,"final_interface_only":True,"platform_submitted":False,"private":True},"Renamed replay not passed")
    rows={i["name"]:i for i in read(r,"results.json")}
    raw=b.read("collision-free-draft.zip");require(digest(raw)=="8713a7639fa70cc111aaf4fc4bce8c12dc348919de522e2cc2c39b8c1ad2ffa2","Draft digest mismatch")
    with zipfile.ZipFile(io.BytesIO(raw)) as d:
        manifest=read(d,"manifest.json")
        items=[read(d,"draft/"+i["kind"]+"/"+i["name"].replace(".","_")+".json") for i in manifest["items"]]
require(len(items)==239 and manifest["private"] and manifest["environment"]==ENV,"Draft identity")
external=manifest["upstream_theorems"]
require(external=={"TauCeti.tendsto_primeCount_univ_atTop":"04e0d88a-b139-4bb2-8964-cf98e0be9822","NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet":"5498c618-d588-450e-92d3-c92a702e123e"},"Upstream mismatch")
meta=json.loads(Path("prove2me/final_wave_metadata.json").read_text())
target="FourCubesMinimum.sharp_parameters"
require(manifest["unconditional_target"]==target,"Target mismatch")
wanted=set(meta["definitions"])|set(meta["theorems"])|{target}
require(len(wanted)==92 and wanted=={i["name"] for i in items}-done,"Reviewed metadata mismatch")
require(len(meta["definitions"])==17 and len(meta["theorems"])==74,"Unexpected counts")
ready=set(done)|set(external);batch=[]
for i in items:
    n=i["name"];k=i["kind"];req=i["request"]
    if n not in wanted:continue
    require(req["private"] is True and req["env"]==ENV,"Private pinned environment only")
    deps=i["dependencies"] if k=="definition" else i["definitions"]+i["children"]
    require(set(deps)<=ready,n+": dependencies not topological")
    if k=="definition":
        require(rows[n]["status"]=="passed" and digest(req["definition"].encode())==i["sha256"],"Definition audit mismatch")
        req[k+"_title"],req["natural_language_statement"]=meta["definitions"][n]
    else:
        require(digest(i["solution"].encode())==i["solution_sha256"],"Proof bytes mismatch")
        stub=req["preamble"]+req["formal_statement"]+("\n" if n==target else "")
        require(digest(stub.encode())==i["stub_sha256"],n+": statement bytes mismatch")
        if n==target:
            require(rows[n]["status"]=="interface_only" and set(i["children"])=={"FourCubesStatement.sharp_parameters"}|set(external),"Unconditional closure interface mismatch")
            i["explanation"]="The conditional sharp-parameter theorem is applied with the DensityInputs instance over Q. Its two fields are supplied by the existing proved TauCeti prime-counting theorem and the Chebotarev Frobenius-density theorem, in the same pinned Mathlib environment. This removes the conditional instance parameter; the least arities are 10 for primitive targets and 11 for all integer targets."
        else:
            require(rows[n]["status"]=="passed","Missing supporting proof replay")
            req[k+"_title"],req["natural_language_statement"],i["explanation"]=meta["theorems"][n]
    require("pending review" not in req["natural_language_statement"].lower(),"Unreviewed metadata")
    batch.append(i);ready.add(n)
require(len(batch)==92 and batch[-1]["name"]==target,"Final batch mismatch")
dump(out/"prior.json",prior);dump(out/"batch.json",batch);dump(out/"upstreams.json",external)
dump(out/"plan.json",{"private":True,"prior":147,"new":92,"definitions":17,"supporting_theorems":74,"final_target":target,"upstream":external})
print("FINAL_BATCH_PREPARED",len(prior),len(batch),flush=True)

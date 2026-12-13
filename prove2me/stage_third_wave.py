#!/usr/bin/env python3
"""Reconcile the first 47 private nodes and stage the next reviewed batch."""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from minimum_api import API,ENV
from minimum_resume import Resume,Pause,Stop,require
firstpath,secondpath,replaypath,out=map(Path,sys.argv[1:5])
out.mkdir(parents=True,exist_ok=True)
def check(p,sha):
    require(hashlib.sha256(p.read_bytes()).hexdigest()==sha,"Evidence digest mismatch: "+p.name)
check(firstpath,"6244d9369b59d076fccb4d943780f0f915a4e7b49af5a1394f4e945a897da1ff")
check(secondpath,"af69703aab130e3d29d9a11cacf0835117ff0cb4a89ba072df4ef9a4131d83ff")
check(replaypath,"845773ba40a1d7b4ecd7a7e9e77f4a6e2bb2c3fdc948c28c9c722afcc7539cfb")
with zipfile.ZipFile(firstpath) as a,zipfile.ZipFile(secondpath) as b,zipfile.ZipFile(replaypath) as r:
    prev=json.loads(b.read("status.json"))
    require(prev["status"]=="all-private-verified" and prev["private"] and not prev["public_release"],"Second wave not verified")
    first=json.loads(a.read("first-wave.json"))
    second=json.loads(b.read("second-wave.json"))
    prior=first+second;done=set(prev["completed"])
    require(len(prior)==len(done)==47 and done=={i["name"] for i in prior},"Prior ledger mismatch")
    raw=a.read("collision-free-draft.zip")
    require(hashlib.sha256(raw).hexdigest()=="8713a7639fa70cc111aaf4fc4bce8c12dc348919de522e2cc2c39b8c1ad2ffa2","Renamed draft digest mismatch")
    audit=json.loads(r.read("DRAFT_REPLAY_PASS.json"))
    require(audit=={"supporting_nodes":238,"final_interface_only":True,"platform_submitted":False,"private":True},"Renamed replay audit not passed")
    rows={i["name"]:i for i in json.loads(r.read("results.json"))}
    with zipfile.ZipFile(io.BytesIO(raw)) as d:
        manifest=json.loads(d.read("manifest.json"))
        items=[json.loads(d.read("draft/"+i["kind"]+"/"+i["name"].replace(".","_")+".json")) for i in manifest["items"]]
meta=json.loads(Path("prove2me/third_wave_metadata.json").read_text())
wanted=set(meta["definitions"])|set(meta["theorems"])
require(len(wanted)==25 and not wanted&done,"Unexpected reviewed node set")
batch=[]
ready=set(done)
for i in items:
    name=i["name"];k=i["kind"];req=i["request"]
    if name not in wanted:continue
    require(rows[name]["status"]=="passed",name+": missing successful renamed replay")
    require(req["private"] is True and req["env"]==ENV,"Private pinned environment required")
    ds=i["dependencies"] if k=="definition" else i["definitions"]+i["children"]
    require(set(ds)<=ready,name+": dependency not ready")
    fields=meta["definitions" if k=="definition" else "theorems"][name]
    req[k+"_title"],req["natural_language_statement"]=fields[:2]
    if k=="theorem":
        require(len(fields)==3,"Missing proof explanation")
        i["explanation"]=fields[2]
        require(hashlib.sha256(i["solution"].encode()).hexdigest()==i["solution_sha256"],"Solution digest mismatch")
        require(hashlib.sha256((req["preamble"]+req["formal_statement"]).encode()).hexdigest()==i["stub_sha256"],"Statement digest mismatch")
    else:
        require(hashlib.sha256(req["definition"].encode()).hexdigest()==i["sha256"],"Definition digest mismatch")
    batch.append(i);ready.add(name)
require({i["name"] for i in batch}==wanted,"Reviewed metadata does not match draft")
(out/"third-wave.json").write_text(json.dumps(batch,ensure_ascii=False,indent=2)+"\n")
report={"status":"private-staging","private":True,"public_release":False,"prior_nodes":len(prior),"new_nodes":len(batch),"selected_nodes":len(prior)+len(batch)}
def save():
    t=out/"status.json.tmp";t.write_text(json.dumps(report,indent=2)+"\n");t.replace(out/"status.json")
save()
print("THIRD_WAVE_PREPARED",len(batch),sum(i["kind"]=="definition" for i in batch),sum(i["kind"]=="theorem" for i in batch),flush=True)
try:
    api=API()
    profile=api.call("/me")
    report["licensing_status"]=(profile.get("licensing") or {}).get("status")
    envs=api.call("/environments")["environments"]
    require(any(x["mathlib_rev"]==ENV and x["toolchain"]=="leanprover/lean4:v4.33.1" for x in envs),"Environment mismatch")
    for i in prior:
        require(len(api.lookup(i))==1,i["name"]+": missing prior record; stop")
    Resume(api,prior+batch,ENV,report,save,per_job=55*60,run_seconds=310*60).run()
except Pause as e:
    report["status"]="paused-resumable";report["reason"]=str(e);save();print("PAUSED:",str(e),flush=True);sys.exit(75)
except (Stop,RuntimeError) as e:
    report["status"]="stopped-inspection-required";report["reason"]=str(e);save();print("STOP:",str(e),flush=True);sys.exit(1)
except Exception as e:
    report["status"]="stopped-unexpected-response";report["error_class"]=type(e).__name__;save();print("STOP: unexpected response; reconcile account history before retry.",flush=True);sys.exit(1)

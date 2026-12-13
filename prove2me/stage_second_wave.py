#!/usr/bin/env python3
"""Resume the successful first wave, then stage reviewed nodes with ready dependencies."""
import hashlib,io,json,sys,zipfile
from pathlib import Path
from minimum_api import API,ENV
from minimum_resume import Resume,Pause,Stop,require
archive=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
require(hashlib.sha256(archive.read_bytes()).hexdigest()=="6244d9369b59d076fccb4d943780f0f915a4e7b49af5a1394f4e945a897da1ff","First-wave evidence digest mismatch")
with zipfile.ZipFile(archive) as z:
    previous=json.loads(z.read("submission/status.json"))
    require(previous["status"]=="all-private-verified" and previous["private"] and not previous["public_release"],"First wave not verified")
    first=json.loads(z.read("first-wave.json"))
    done=set(previous["completed"])
    require(len(done)==11 and done=={i["name"] for i in first},"First-wave set mismatch")
    raw=z.read("collision-free-draft.zip")
    require(hashlib.sha256(raw).hexdigest()=="8713a7639fa70cc111aaf4fc4bce8c12dc348919de522e2cc2c39b8c1ad2ffa2","Draft digest mismatch")
    with zipfile.ZipFile(io.BytesIO(raw)) as a:
        manifest=json.loads(a.read("manifest.json"))
        items=[json.loads(a.read("draft/"+i["kind"]+"/"+i["name"].replace(".","_")+".json")) for i in manifest["items"]]
meta=json.loads(Path("prove2me/second_wave_metadata.json").read_text())
wanted=set(meta["definitions"])|set(meta["theorems"])
require(not wanted&done,"Unexpected repeated name")
batch=[]
for i in items:
    name=i["name"];k=i["kind"];req=i["request"]
    if name not in wanted:continue
    require(req["private"] is True and req["env"]==ENV,"Private pinned environment required")
    ds=i["dependencies"] if k=="definition" else i["definitions"]+i["children"]
    require(set(ds)<=done,name+": dependency not in confirmed first wave")
    require(name not in set(manifest["renamed_theorems"].values()),"Renamed node must wait for replay")
    fields=meta["definitions" if k=="definition" else "theorems"][name]
    req[k+"_title"],req["natural_language_statement"]=fields[:2]
    if k=="theorem":
        require(len(fields)==3,"Missing proof explanation")
        i["explanation"]=fields[2]
        require(hashlib.sha256(i["solution"].encode()).hexdigest()==i["solution_sha256"],"Solution digest mismatch")
    else:
        require(hashlib.sha256(req["definition"].encode()).hexdigest()==i["sha256"],"Definition digest mismatch")
    batch.append(i)
require({i["name"] for i in batch}==wanted,"Reviewed metadata does not match draft")
(out/"second-wave.json").write_text(json.dumps(batch,ensure_ascii=False,indent=2)+"\n")
report={"status":"private-staging","private":True,"public_release":False,"prior_nodes":11,"new_nodes":len(batch),"selected_nodes":len(first)+len(batch)}
def save():
    t=out/"status.json.tmp";t.write_text(json.dumps(report,indent=2)+"\n");t.replace(out/"status.json")
save()
print("SECOND_WAVE_PREPARED",len(batch),sum(i["kind"]=="definition" for i in batch),sum(i["kind"]=="theorem" for i in batch),flush=True)
try:
    api=API()
    profile=api.call("/me")
    report["licensing_status"]=(profile.get("licensing") or {}).get("status")
    envs=api.call("/environments")["environments"]
    require(any(x["mathlib_rev"]==ENV and x["toolchain"]=="leanprover/lean4:v4.33.1" for x in envs),"Environment mismatch")
    # Resume validates exact existing records and accepted proofs before
    # progressing; no first-wave creation is allowed to happen silently.
    for i in first:
        require(len(api.lookup(i))==1,i["name"]+": missing first-wave record; stop")
    Resume(api,first+batch,ENV,report,save,per_job=55*60,run_seconds=310*60).run()
except Pause as e:
    report["status"]="paused-resumable";report["reason"]=str(e);save();print("PAUSED:",str(e),flush=True);sys.exit(75)
except (Stop,RuntimeError) as e:
    report["status"]="stopped-inspection-required";report["reason"]=str(e);save();print("STOP:",str(e),flush=True);sys.exit(1)
except Exception as e:
    report["status"]="stopped-unexpected-response";report["error_class"]=type(e).__name__;save();print("STOP: unexpected response; reconcile account history before retry.",flush=True);sys.exit(1)

#!/usr/bin/env python3
"""Send the reviewed, exact first wave only. Stop on any unexpected result."""
import json,sys
from pathlib import Path
from minimum_api import API,ENV
from minimum_resume import Resume,Pause,Stop,require
p=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
items=json.loads(p.read_text())
require(len(items)==11 and sum(i["kind"]=="definition" for i in items)==9,"Wrong first wave")
require(all(i["request"]["private"] is True and i["request"]["env"]==ENV for i in items),"Private staging only")
report={"status":"private-staging","private":True,"public_release":False,"selected_nodes":len(items)}
def save():
    t=out/"status.json.tmp";t.write_text(json.dumps(report,indent=2)+"\n");t.replace(out/"status.json")
save()
try:
    api=API()
    profile=api.call("/me")
    report["licensing_status"]=(profile.get("licensing") or {}).get("status")
    envs=api.call("/environments")["environments"]
    require(any(x["mathlib_rev"]==ENV and x["toolchain"]=="leanprover/lean4:v4.33.1" for x in envs),"Environment mismatch")
    # No license acceptance, no public-release endpoint, no retries of writes.
    session=Resume(api,items,ENV,report,save,per_job=55*60,run_seconds=310*60)
    session.run()
except Pause as e:
    report["status"]="paused-resumable";report["reason"]=str(e);save();print("PAUSED:",str(e),flush=True);sys.exit(75)
except (Stop,RuntimeError) as e:
    report["status"]="stopped-inspection-required";report["reason"]=str(e);save();print("STOP:",str(e),flush=True);sys.exit(1)
except Exception as e:
    report["status"]="stopped-unexpected-response";report["error_class"]=type(e).__name__;save();print("STOP: unexpected response; reconcile account history before retry.",flush=True);sys.exit(1)

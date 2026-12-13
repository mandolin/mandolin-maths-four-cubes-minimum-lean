#!/usr/bin/env python3
"""Inspect the existing sketch; submit a new, audited direct proof only if needed."""
import json,re,sys,time,hashlib
from pathlib import Path
from minimum_api import API,ENV
from minimum_resume import Resume,require,page_rows,identifier,encoded,norm,PROOF_BUSY,PROOF_END
from urllib.parse import urlencode
w=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
data=json.loads((w/"repair.json").read_text());old,new,child=data["old"],data["new"],data["child"]
audit=(out/"lean-audit.log").read_text()
require(re.search(r"'solution' depends on axioms: \[(?:[^\]]*)\]",audit) or "'solution' does not depend on any axioms" in audit,"No Lean axiom audit")
match=re.search(r"'solution' depends on axioms: \[([^\]]*)\]",audit)
require(not match or {x.strip() for x in match[1].split(",")}<={"propext","Classical.choice","Quot.sound"},"Unexpected axioms")
require(hashlib.sha256(new["solution"].encode()).hexdigest()==new["solution_sha256"] and new["solution"]==(w/"direct.lean").read_text(),"Direct proof source mismatch")
api=API();report={"private":True,"public_release":False,"name":old["name"],"status":"checking"}
def save():
    (out/"repair-status.json").write_text(json.dumps(report,indent=2)+"\n")
def finish(status):report["status"]=status;save();print("REPAIR_STATUS",status,flush=True)
session=Resume(api,[],ENV,{},lambda:None,poll_seconds=7,per_job=55*60);session.journal_file=None
try:
    require(old["request"]["private"] is True and old["request"]["env"]==ENV,"Private only")
    rr=api.lookup(child);require(len(rr)==1,"Schur dependency missing")
    session.validate_record(child,rr[0]);report["child_status"]=rr[0].get("status")
    recs=api.lookup(old);require(len(recs)==1,"Pole theorem missing")
    rec=recs[0];rid=session.validate_record(old,rec);report["initial_target_status"]=rec.get("status");save()
    def attempts():
        return page_rows(api,"/theorems/"+encoded(rid)+"/submissions",{},("submissions",))
    history=attempts()
    exact_old=[];exact_new=[]
    for s in history:
        sid=identifier(s,("id","submission_id"))
        require(s.get("theorem_id")==rid and s.get("status") in PROOF_BUSY|PROOF_END,"Unexpected proof history")
        raw=api.call("/submissions/"+encoded(sid)+"/solution")
        if norm(raw.get("content"))==norm(old["solution"]):exact_old.append(s)
        elif norm(raw.get("content"))==norm(new["solution"]):exact_new.append(s)
        else:raise RuntimeError("Unrecognized proof source; inspect before writes")
    require(len(exact_old)==1 and exact_old[0]["status"] in {"SKETCH_ACCEPTED","ACCEPTED"},"Original proof status changed unexpectedly")
    report["original_proof_status"]=exact_old[0]["status"]
    original_id=identifier(exact_old[0],("id","submission_id"))
    detail=api.call("/verify?"+urlencode({"submission_id":original_id}))
    # Keep only a minimal authenticated diagnostic, not the raw response.
    report["verify_status"]=detail.get("status")
    report["diagnostic_keys"]=sorted(detail.keys())
    save()
    if rec.get("status")=="Proved" and rr[0].get("status")=="Proved" and not exact_new:
        finish("already-proved-after-resolution");sys.exit(0)
    require(rec.get("status") in ("Open","Proved"),"Unexpected target state")
    require(len(exact_new)<=1,"Multiple direct attempts; inspect")
    if exact_new:
        s=exact_new[0];sid=identifier(s,("id","submission_id"))
        require(s["status"] in {"PENDING","ACCEPTED"},"Direct attempt already rejected; no repeat")
    else:
        require(rec.get("status")=="Open","Already proved; do not add an unnecessary submission")
        # This is a new proof (not a retry of the sketch), independently
        # checked to have no theorem imports and only standard axioms.
        report["status"]="direct-proof-intent";save()
        ans=api.proof(rid,new["solution"],new["explanation"])
        sid=identifier(ans,("submission_id","id"))
    report["status"]="direct-proof-queued";save()
    result=session.poll(new,"/verify?"+urlencode({"submission_id":sid}),"proof",sid,"ACCEPTED",PROOF_BUSY,PROOF_END)
    require(result.get("theorem_id")==rid,"Proof target mismatch")
    session.exact_solution(sid,new)
    latest=api.lookup(old)
    require(len(latest)==1 and session.validate_record(old,latest[0])==rid and latest[0].get("status")=="Proved","Target not yet Proved")
    finish("direct-accepted")
except Exception as e:
    report["error_class"]=type(e).__name__;report["reason"]=str(e) if isinstance(e,RuntimeError) else "unexpected response"
    finish("inspection-required");sys.exit(1)

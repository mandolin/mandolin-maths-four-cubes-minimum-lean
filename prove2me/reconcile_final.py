#!/usr/bin/env python3
"""Read-only post-acceptance reconciliation. The only POST is token refresh."""
import hashlib,json,sys,zipfile
from pathlib import Path
from minimum_api import API,ENV
from minimum_resume import Resume,require,page_rows,identifier,encoded,norm
p=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
require(hashlib.sha256(p.read_bytes()).hexdigest()=="2332e31d1e941211ecdd1ccb2b1cae7579b857d785f22ff2981db68989d20d07","Final archive digest mismatch")
with zipfile.ZipFile(p) as z:
    items=json.loads(z.read("prepared/prior.json"))+json.loads(z.read("prepared/batch.json"))
    final=json.loads(z.read("submission/FINAL_PROVED.json"))
    status=json.loads(z.read("submission/status.json"))
require(final==json.loads(Path("prove2me/acceptance/FINAL_PROVED.json").read_text()),"Receipt mismatch")
require(status["status"]=="all-private-verified" and status["private"] and not status["public_release"] and not status["failed"] and not status["blocked"] and not status.get("deferred"),"Incomplete original ledger")
require(len(items)==239 and len({i["name"] for i in items})==239 and {i["name"] for i in items}==set(status["completed"]),"Node set mismatch")
require(sum(i["kind"]=="definition" for i in items)==45,"Definition count")
require(items[-1]["name"]==final["theorem_name"] and items[-1]["solution"]==Path("prove2me/acceptance/solution.lean").read_text(),"Final closure source mismatch")
class ReadOnlyAPI(API):
    def call(self,path,method="GET",*args,**kwargs):
        require(method=="GET" or (method=="POST" and path=="/agent/refresh" and kwargs.get("auth",True) is False),"Mutation forbidden")
        return super().call(path,method,*args,**kwargs)
api=ReadOnlyAPI()
require(any(x["mathlib_rev"]==ENV and x["toolchain"]=="leanprover/lean4:v4.33.1" for x in api.call("/environments")["environments"]),"Pinned environment unavailable")
checker=Resume(api,[],ENV,{},lambda:None);checker.journal_file=None
report={"private":True,"public_release":False,"mode":"read-only","checked":[],"upstreams":[],"status":"in-progress"}
def save():
    (out/"reconciliation.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
save()
try:
    for name,rid in final["upstreams"].items():
        rows=api.lookup({"kind":"theorem","name":name})
        require(len(rows)==1 and rows[0].get("theorem_id")==rid and rows[0].get("status")=="Proved" and rows[0].get("mathlib_rev")==ENV and not rows[0].get("deprecated_at") and not rows[0].get("deprecated"),name+": upstream record mismatch")
        proofs=page_rows(api,"/theorems/"+encoded(rid)+"/submissions",{},("submissions",))
        require(any(s.get("status")=="ACCEPTED" and s.get("theorem_id")==rid and not s.get("deprecated_at") for s in proofs),name+": no active accepted upstream proof")
        report["upstreams"].append({"name":name,"status":"Proved","theorem_id":rid});save()
    for i in items:
        n=i["name"];k=i["kind"]
        require(i["request"]["private"] is True and i["request"]["env"]==ENV,"Expected private environment")
        rows=api.lookup(i);require(len(rows)==1,n+": missing record")
        rid=checker.validate_record(i,rows[0])
        entry={"name":n,"kind":k,"record_id":rid,"private":True,"exact_record":True}
        if k=="theorem":
            require(rows[0].get("status")=="Proved",n+": theorem not Proved")
            proofs=page_rows(api,"/theorems/"+encoded(rid)+"/submissions",{},("submissions",))
            matched=[]
            for s in proofs:
                if s.get("status")!="ACCEPTED" or s.get("deprecated_at") or s.get("theorem_id")!=rid:continue
                sid=identifier(s,("id","submission_id"))
                raw=api.call("/submissions/"+encoded(sid)+"/solution")
                if isinstance(raw.get("content"),str) and norm(raw["content"])==norm(i["solution"]):matched.append(sid)
            require(matched,n+": exact accepted proof not found")
            entry.update({"status":"Proved","proof_status":"ACCEPTED","matching_submission_ids":matched})
            if n==final["theorem_name"]:
                require(rid==final["theorem_id"] and final["submission_id"] in matched,"Final receipt mismatch")
        else:entry["status"]="verified-definition"
        report["checked"].append(entry);save()
        if len(report["checked"])%25==0:print("RECONCILED",len(report["checked"]),"/239",flush=True)
    require(len(report["checked"])==239 and len(report["upstreams"])==2,"Incomplete reconciliation")
    report["status"]="all-private-reconciled";save()
    print("ALL_PRIVATE_RECONCILED 239 NODES 2 UPSTREAMS FINAL_PROVED",flush=True)
except Exception as e:
    report["status"]="inspection-required";report["error_class"]=type(e).__name__;report["reason"]=str(e) if isinstance(e,RuntimeError) else "unexpected response";save()
    print("READ_ONLY_RECONCILIATION_STOPPED",report["reason"],flush=True);sys.exit(1)

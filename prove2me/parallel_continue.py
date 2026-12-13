#!/usr/bin/env python3
"""Bounded concurrency; isolate node failures, never retry an unconfirmed write."""
import concurrent.futures as cf,hashlib,json,threading,time,sys
from pathlib import Path
from minimum_api import API,ENV
from minimum_resume import Resume,Pause,Stop,require,page_rows,identifier,encoded
work=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
prior=json.loads((work/"prior.json").read_text());batch=json.loads((work/"batch.json").read_text())
class LockedAPI(API):
    def __init__(self):
        super().__init__();self.lock=threading.RLock()
    def call(self,*a,**kw):
        with self.lock:
            result=super().call(*a,**kw)
            time.sleep(.15)
            return result
api=LockedAPI()
require(any(x["mathlib_rev"]==ENV and x["toolchain"]=="leanprover/lean4:v4.33.1" for x in api.call("/environments")["environments"]),"Pinned environment unavailable")
# A single immutable history snapshot. Each selected name has exactly one
# worker and still undergoes an immediate exact-name lookup before any POST.
jobs={}
for kind in ("definition","problem"):
    jobs[kind]=page_rows(api,"/publish-jobs",{"kind":kind},("jobs","publish_jobs","items","results"))
class SnapshotResume(Resume):
    def history(self,item):
        name=item["name"];k=item["kind"];result=[]
        for j in jobs["definition" if k=="definition" else "problem"]:
            if name not in (j.get("definition_name"),j.get("theorem_name"),j.get("name")):continue
            env=j.get("mathlib_rev") or j.get("env")
            if env and env!=self.env:continue
            jid=identifier(j,("id","job_id"))
            detail=self.api.call("/publish-jobs/"+encoded(jid))
            require(identifier(detail,("id","job_id"))==jid and name in (detail.get("definition_name"),detail.get("theorem_name"),detail.get("name")),name+": history mismatch")
            actual=detail.get("mathlib_rev") or detail.get("env")
            if actual and actual!=self.env:continue
            result.append((jid,detail))
        return result
def atomic(p,obj):
    tmp=p.with_suffix(".tmp");tmp.write_text(json.dumps(obj,indent=2)+"\n");tmp.replace(p)
# Re-read the exact prior records and Proved statuses, relying on immutable
# first/second/third-wave ledgers for the already checked proof source.
checker=Resume(api,[],ENV,{},lambda:None);checker.journal_file=None
done=set()
for i in prior:
    rec=api.lookup(i);require(len(rec)==1,i["name"]+": prior missing")
    checker.validate_record(i,rec[0])
    if i["kind"]=="theorem":require(rec[0].get("status")=="Proved",i["name"]+": prior no longer Proved")
    done.add(i["name"])
report={"private":True,"public_release":False,"prior_nodes":len(done),"completed":sorted(done),"failed":[],"blocked":[],"new_nodes":len(batch)}
def save():atomic(out/"status.json",report)
save()
deadline=time.monotonic()+300*60
def worker(i):
    name=i["name"];d=out/"nodes"/name.replace(".","_");d.mkdir(parents=True,exist_ok=True)
    state={"private":True}
    def node_save():atomic(d/"status.json",state)
    s=SnapshotResume(api,[i],ENV,state,node_save,poll_seconds=7,per_job=55*60,run_seconds=max(1,deadline-time.monotonic()))
    s.journal_file=None
    try:
        s.run();return name,"passed",""
    except (Stop,Pause,RuntimeError) as e:return name,"failed",str(e)
    except Exception as e:return name,"failed","unexpected "+type(e).__name__
def deps(i):return set(i["dependencies"] if i["kind"]=="definition" else i["definitions"]+i["children"])
remaining={i["name"]:i for i in batch};active={};failed=set()
with cf.ThreadPoolExecutor(max_workers=4) as pool:
    while remaining or active:
        for n in list(remaining):
            if len(active)>=4:break
            if deps(remaining[n])<=done:
                active[pool.submit(worker,remaining.pop(n))]=n
        if not active:
            report["blocked"]=[{"name":n,"missing":sorted(deps(i)-done)} for n,i in remaining.items()];break
        finished,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
        for f in finished:
            n=active.pop(f);name,status,reason=f.result()
            require(n==name,"Worker mismatch")
            if status=="passed":done.add(n);report["completed"]=sorted(done)
            else:failed.add(n);report["failed"].append({"name":n,"reason":reason})
            print("PARALLEL",status,n,reason,flush=True);save()
report["status"]="all-private-verified" if not report["failed"] and not report["blocked"] else "partial-private-verified"
report["new_completed"]=len(done)-len(prior);save()
print("PARALLEL_SUMMARY",json.dumps({k:report[k] for k in ("status","prior_nodes","new_nodes","new_completed")}),flush=True)
if report["status"]!="all-private-verified":sys.exit(1)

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
target="FourCubesMinimum.sharp_parameters"
external=json.loads((work/"upstreams.json").read_text())
require(external=={"TauCeti.tendsto_primeCount_univ_atTop":"04e0d88a-b139-4bb2-8964-cf98e0be9822","NumberField.Chebotarev.hasNaturalDensity_frobeniusPrimeSet":"5498c618-d588-450e-92d3-c92a702e123e"},"Unexpected external nodes")
def verify_upstreams():
    for name,rid in external.items():
        rec=api.lookup({"kind":"theorem","name":name})
        require(len(rec)==1 and rec[0].get("theorem_id")==rid and rec[0].get("status")=="Proved" and rec[0].get("mathlib_rev")==ENV and not rec[0].get("deprecated_at") and not rec[0].get("deprecated"),name+": expected proved upstream unavailable")
        subs=page_rows(api,"/theorems/"+encoded(rid)+"/submissions",{},("submissions",))
        require(any(x.get("status")=="ACCEPTED" and x.get("theorem_id")==rid and not x.get("deprecated_at") for x in subs),name+": no accepted upstream proof")
    print("UPSTREAMS_CONFIRMED_PROVED",len(external),flush=True)
verify_upstreams()
require(len(prior)==147 and len(batch)==92 and batch[-1]["name"]==target,"Unexpected final queue")

# A single immutable history snapshot. Each selected name has exactly one
# worker and still undergoes an immediate exact-name lookup before any POST.
jobs={}
for kind in ("definition","problem"):
    jobs[kind]=page_rows(api,"/publish-jobs",{"kind":kind},("jobs","publish_jobs","items","results"))
class SnapshotResume(Resume):
    def poll(self,item,path,phase,ident,good,busy,terminal):
        # A sketch may be a temporary server state while a proved child
        # propagates. It is NOT a completed proof. Allow up to 180 seconds
        # for this state to resolve, without creating another submission.
        if phase!="proof":
            return super().poll(item,path,phase,ident,good,busy,terminal)
        end=min(self.deadline,self.clock()+self.per_job)
        sketch_end=None;last=None
        while self.clock()<end:
            row=self.api.call(path);status=row.get("status")
            require(status==good or status in busy or status in terminal,item["name"]+": unknown proof status")
            if status!=last:
                self.event(item,phase,status,ident);last=status
            if status==good:return row
            if status=="SKETCH_ACCEPTED":
                if sketch_end is None:sketch_end=min(end,self.clock()+180)
                if self.clock()>=sketch_end:
                    raise Pause(item["name"]+": sketch still awaiting dependency closure; do not resubmit")
            else:
                require(status in busy,item["name"]+": terminal proof "+str(status))
            self.sleep(min(self.poll_seconds,max(0,end-self.clock())))
        raise Pause(item["name"]+": proof status still pending; no resubmission")
    def proof_or_resume(self,item,record,rid):
        # Existing exact sketch on an Open theorem is a resumable wait,
        # not an invitation to post a duplicate proof.
        if record.get("status")=="Open":
            attempts=page_rows(self.api,"/theorems/"+encoded(rid)+"/submissions",{},("submissions",))
            sketches=[s for s in attempts if s.get("status")=="SKETCH_ACCEPTED"]
            if sketches:
                require(len(sketches)==1 and len(attempts)==1,item["name"]+": ambiguous sketch history")
                s=sketches[0];sid=identifier(s,("id","submission_id"))
                require(s.get("theorem_id")==rid,"Foreign sketch")
                self.exact_solution(sid,item)
                self.poll(item,"/verify?submission_id="+encoded(sid),"proof",sid,"ACCEPTED",{"PENDING"},{"ACCEPTED","SKETCH_ACCEPTED","FAILED","ERROR","CE","WA","SORRY"})
                latest=self.get_record(item)
                if not latest or latest.get("status")!="Proved":raise Pause(item["name"]+": accepted proof awaiting Proved record")
                require(self.validate_record(item,latest)==rid,"Theorem changed")
                return super().proof_or_resume(item,latest,rid)
        return super().proof_or_resume(item,record,rid)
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
report={"private":True,"public_release":False,"prior_nodes":len(done),"completed":sorted(done),"failed":[],"deferred":[],"blocked":[],"new_nodes":len(batch)}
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
        if name==target:verify_upstreams()
        s.run();return name,"passed",""
    except Pause as e:return name,"deferred",str(e)
    except (Stop,RuntimeError) as e:return name,"failed",str(e)
    except Exception as e:return name,"failed","unexpected "+type(e).__name__
def deps(i):return set(i["dependencies"] if i["kind"]=="definition" else i["definitions"]+i["children"])
remaining={i["name"]:i for i in batch};active={};failed=set()
with cf.ThreadPoolExecutor(max_workers=4) as pool:
    while remaining or active:
        for n in list(remaining):
            if len(active)>=4:break
            if deps(remaining[n])<=done|set(external) and (n!=target or len(done)==238):
                active[pool.submit(worker,remaining.pop(n))]=n
        if not active:
            report["blocked"]=[{"name":n,"missing":sorted(deps(i)-done-set(external))} for n,i in remaining.items()];break
        finished,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
        for f in finished:
            n=active.pop(f);name,status,reason=f.result()
            require(n==name,"Worker mismatch")
            if status=="passed":done.add(n);report["completed"]=sorted(done)
            elif status=="deferred":report["deferred"].append({"name":n,"reason":reason})
            else:failed.add(n);report["failed"].append({"name":n,"reason":reason})
            print("PARALLEL",status,n,reason,flush=True);save()
report["status"]="all-private-verified" if not report["failed"] and not report["blocked"] and not report["deferred"] else "partial-private-verified"
report["new_completed"]=len(done)-len(prior);save()
print("PARALLEL_SUMMARY",json.dumps({k:report[k] for k in ("status","prior_nodes","new_nodes","new_completed")}),flush=True)
if len(done)==239 and target in done:
    final_item=next(i for i in batch if i["name"]==target)
    records=api.lookup(final_item)
    require(len(records)==1,"Final theorem missing after verification")
    rid=checker.validate_record(final_item,records[0])
    require(records[0].get("status")=="Proved","Final theorem not proved")
    proofs=page_rows(api,"/theorems/"+encoded(rid)+"/submissions",{},("submissions",))
    accepted=[]
    for proof in proofs:
        if proof.get("status")!="ACCEPTED" or proof.get("deprecated_at"):continue
        sid=identifier(proof,("id","submission_id"))
        raw=api.call("/submissions/"+encoded(sid)+"/solution")
        if isinstance(raw.get("content"),str) and raw["content"].replace("\r\n","\n").strip()==final_item["solution"].replace("\r\n","\n").strip():accepted.append(sid)
    require(accepted,"Final exact proof not accepted")
    atomic(out/"FINAL_PROVED.json",{"private":True,"public_release":False,"theorem_name":target,"theorem_id":rid,"submission_id":accepted[0],"status":"Proved","proof_status":"ACCEPTED","nodes":239,"upstreams":external})
    print("FINAL_PROVED",target,flush=True)

if report["status"]!="all-private-verified":sys.exit(1)

#!/usr/bin/env python3
"""Create a PRIVATE proposal referencing existing accepted nodes only.
Never launch, share, release, create a theorem, or submit a proof.
"""
import hashlib,json,sys,zipfile
from pathlib import Path
from urllib.parse import urlencode
from minimum_api import API,ENV
from minimum_resume import require,page_rows,encoded

p=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
require(hashlib.sha256(p.read_bytes()).hexdigest()=="04aab10d715a79a9064c96b49df5c7566c59c3d2e34018a4ce8c42098b4c44f9","Reconciliation digest mismatch")
with zipfile.ZipFile(p) as z:
    report=json.loads(z.read("reconciliation.json"))
require(report["status"]=="all-private-reconciled" and report["private"] is True and not report["public_release"],"Private reconciliation incomplete")
by={i["name"]:i for i in report["checked"]}
require(len(by)==239 and all(x["private"] and x["exact_record"] for x in by.values()),"Incomplete reconciliation")
goal="FourCubesMinimum.sharp_parameters"
receipt=json.loads(Path("prove2me/acceptance/FINAL_PROVED.json").read_text())
require(by[goal]["record_id"]==receipt["theorem_id"] and receipt["submission_id"] in by[goal]["matching_submission_ids"],"Goal receipt mismatch")
name="The Minimum Number of Free Integer Parameters for the Four-Cube Equation"
description=r"""## The problem

Consider the integer solutions of
$$x^3+y^3+z^3+w^3=0.$$
How many unrestricted integer inputs are needed to describe all these solutions by a finite family of polynomial maps?

A cover consists of finitely many rational-coefficient polynomial maps, each mapping every integer input to an integral solution. The arity bound is the largest number of inputs of a map in the family. Every required target must be reached, up to permutation of the four output coordinates. A primitive target has coordinate gcd one; a cover of primitive targets may also produce nonprimitive solutions.

## Main result

The sharp arity is 10 for primitive targets and 11 for all integral targets. Both attainment and the matching lower bounds are asserted; neither a minimal number of maps nor coverage by one fixed ordered map is asserted.

## Source and verification

Wang Mite, *The Minimum Number of Free Integer Parameters for the Four-Cube Equation*, preprint v1.1, Section 1, Theorem, p. 1. The source is identified in the goal's existing record. This proposal references the already verified private Lean development in the pinned Lean 4.33.1 / Mathlib environment. The final proof uses the existing proved prime-counting limit and Chebotarev density results to discharge the analytic inputs. The mission is intended to organize the verified proof graph and its key intermediate results, not to re-submit proofs. Formal verification is distinct from independent mathematical peer review."""
milestones=[
("FourCubes.ordered_solution_preimage_with_multiplier","Attainment: exact polynomial recovery","The explicit eleven-input integer-polynomial map reaches every integral solution in one of three cyclic output orders, with the absolute scale equal to the content of the target."),
("FourCubes.Minimum.minimum_eleven_classes_independent","Cotangent-space obstruction","Under the stated injectivity and Eisenstein-root hypotheses, the eleven classes of the exceptional and joining-line table entries are linearly independent modulo the square of the origin ideal."),
("FourCubes.Minimum.minimum_rational_table_inverse_requires_eleven_coordinates","Eleven-coordinate inverse obstruction","If n ordinary rational polynomials in the rational table field express all 22 table coordinates polynomially, then n is at least eleven."),
("FourCubes.Minimum.minimum_primitive_root_avoidance_of_primes","Arithmetic avoidance on primitive test values","The Hilbert prime avoidance proposition implies primitive root avoidance; the Lean definitions specify the congruence and nonvanishing conditions."),
("FourCubes.Minimum.minimum_primitive_integer_valued_cover_parameters_of_root_avoidance","Lower bound for primitive targets","Assuming primitive root avoidance, finite integer-valued rational-polynomial covers of the primitive solutions up to permutation require an input arity of at least ten."),
("FourCubes.Minimum.minimum_all_integer_valued_cover_parameters_of_root_avoidance","Lower bound for all integral targets","Assuming primitive root avoidance, finite integer-valued rational-polynomial covers of all integral solutions up to permutation require an input arity of at least eleven."),
]
selected=[x[0] for x in milestones]+[goal]
require(all(n in by and by[n]["kind"]=="theorem" and by[n]["status"]=="Proved" and by[n]["proof_status"]=="ACCEPTED" for n in selected),"Selected theorem missing")
ids={n:by[n]["record_id"] for n in selected}
class PrivateProposalAPI(API):
    def call(self,path,method="GET",*args,**kwargs):
        if method!="GET":
            obj=kwargs.get("obj",args[0] if args else None)
            if path=="/agent/refresh":
                require(method=="POST" and kwargs.get("auth",True) is False,"Unexpected auth call")
            elif path=="/mission-proposals":
                require(method=="POST" and isinstance(obj,dict) and obj.get("visibility")=="private","Only private proposal creation is allowed")
            elif path.startswith("/mission-proposals/"):
                parts=path.strip("/").split("/")
                require((method=="PATCH" and len(parts)==2 and isinstance(obj,dict) and obj.get("visibility")=="private") or (method=="POST" and len(parts)==3 and parts[-1] in ("items","milestones") and isinstance(obj,dict) and (obj.get("kind")=="reference" if parts[-1]=="items" else "item_id" in obj)),"Disallowed proposal operation")
            else:raise RuntimeError("Mutation forbidden")
        return super().call(path,method,*args,**kwargs)
api=PrivateProposalAPI()
status={"private":True,"public_release":False,"human_launch_required":True,"name":name,"status":"checking"}
def save():
    (out/"mission-draft-status.json").write_text(json.dumps(status,indent=2,ensure_ascii=False)+"\n")
save()
def ident(row):
    x=row.get("id") or row.get("proposal_id") or row.get("item_id")
    require(isinstance(x,str) and x,"Missing record id");return x
def unwrap(x,k):
    require(isinstance(x,dict),"Unexpected response")
    return x.get(k,x)
try:
    # Confirm all referenced theorems are still proved and private.
    for n,rid in ids.items():
        rows=api.lookup({"kind":"theorem","name":n})
        require(len(rows)==1 and rows[0].get("theorem_id")==rid and rows[0].get("visibility")=="private" and rows[0].get("status")=="Proved" and rows[0].get("mathlib_rev")==ENV and not rows[0].get("deprecated_at"),n+": expected private proved record unavailable")
    # Do not duplicate a live mission or another proposal for this paper.
    # A full title (>8 words) requests literal-title matching per the
    # documented API. Paginate even if the endpoint returns fuzzy hits.
    missions=page_rows(api,"/missions",{"q":name},("missions","items","results"))
    print("MISSION_SEARCH_ROWS",len(missions),flush=True)
    existing=[m for m in missions if m.get("name")==name or any(g.get("theorem_id")==ids[goal] for g in m.get("goals",[]))]
    require(len(existing)<=1,"Multiple matching missions")
    if existing:
        m=existing[0]
        require(m.get("visibility")=="private" and any(g.get("theorem_id")==ids[goal] for g in m.get("goals",[])),"Conflicting existing mission")
        status.update({"status":"already-live-private","mission_id":ident(m),"mission_status":m.get("status"),"human_launch_required":False})
        save();print("MISSION_ALREADY_LIVE_PRIVATE",flush=True);sys.exit(0)
    proposals=page_rows(api,"/mission-proposals",{},("proposals","mission_proposals","items","results"))
    matches=[]
    for row in proposals:
        if row.get("name")==name:
            matches.append(unwrap(api.call("/mission-proposals/"+encoded(ident(row))),"proposal"))
    require(len(matches)<=1,"Duplicate proposals; inspect before writes")
    fields=api.call("/fields?"+urlencode({"q":"number theory","limit":50,"offset":0}))
    fs=[f for f in fields.get("fields",[]) if f.get("slug")=="number-theory" or f.get("name","").casefold()=="number theory"]
    require(len(fs)==1,"Number Theory field not uniquely identified")
    fid=ident(fs[0])
    if matches:
        proposal=matches[0]
        require(proposal.get("visibility")=="private" and proposal.get("status")=="Draft","Existing proposal not a private editable draft")
        require(proposal.get("env",proposal.get("mathlib_rev"))==ENV,"Existing proposal environment mismatch")
    else:
        proposal=unwrap(api.call("/mission-proposals","POST",{"name":name,"description":description,"mission_type":"ResearchPaper","field_ids":[fid],"env":ENV,"visibility":"private"}),"proposal")
    pid=ident(proposal);base="/mission-proposals/"+encoded(pid)
    status.update({"proposal_id":pid,"status":"draft-created"});save()
    def detail():
        x=unwrap(api.call(base),"proposal")
        require(ident(x)==pid and x.get("visibility")=="private" and x.get("status")=="Draft","Proposal no longer a private draft")
        return x
    proposal=detail()
    require(proposal.get("env",proposal.get("mathlib_rev"))==ENV,"Unexpected proposal environment")
    def item_map(x):
        result={}
        for i in x.get("items",[]):
            require(i.get("kind")=="reference" and i.get("theorem_id") in ids.values(),"Existing unrelated/draft item; stop without altering")
            rid=i["theorem_id"];require(rid not in result,"Duplicate reference")
            result[rid]=ident(i)
        return result
    refs=item_map(proposal)
    for n in selected:
        rid=ids[n]
        if rid not in refs:
            api.call(base+"/items","POST",{"kind":"reference","theorem_id":rid})
            refs=item_map(detail())
            require(rid in refs,"Reference write not visible")
        status["references"]=len(refs);save()
    order=[refs[ids[n]] for n in selected];goal_item=refs[ids[goal]]
    proposal=detail()
    # Only set the mission's wrapper metadata; no Lean content is changed.
    api.call(base,"PATCH",{"description":description,"field_ids":[fid],"mission_type":"ResearchPaper","visibility":"private","goal_item_ids":[goal_item],"item_order":order})
    proposal=detail()
    require(proposal.get("goal_item_ids")==[goal_item] and proposal.get("item_order")==order,"Goal/order mismatch")
    for n,title,desc in milestones:
        api.call(base+"/milestones","POST",{"item_id":refs[ids[n]],"milestone_title":title,"milestone_description":desc})
    proposal=detail()
    raw=api.call(base+"/milestones")
    ms=raw if isinstance(raw,list) else raw.get("milestones")
    require(isinstance(ms,list) and len(ms)==len(milestones),"Milestone count mismatch")
    require(set(item_map(proposal))==set(ids.values()),"Reference set mismatch")
    status.update({"status":"private-draft-ready","proposal_status":"Draft","goal_theorem":goal,"goal_theorem_id":ids[goal],"goal_item_id":goal_item,"references":len(refs),"milestones":len(ms)})
    (out/"proposal-readback.json").write_text(json.dumps(proposal,indent=2,ensure_ascii=False)+"\n")
    (out/"milestone-readback.json").write_text(json.dumps(ms,indent=2,ensure_ascii=False)+"\n")
    save();print("PRIVATE_MISSION_DRAFT_READY",pid,"references",len(refs),"milestones",len(ms),flush=True)
except Exception as e:
    status.update({"status":"inspection-required","error_class":type(e).__name__,"reason":str(e) if isinstance(e,RuntimeError) else "unexpected response"})
    save();print("PRIVATE_MISSION_DRAFT_STOPPED",status["reason"],flush=True);sys.exit(1)

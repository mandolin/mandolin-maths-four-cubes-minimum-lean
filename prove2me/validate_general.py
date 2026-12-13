#!/usr/bin/env python3
"""Generalized isolated declaration replay. Offline; no platform writes.
Uses the verified compiler ranges and candidate plan. The scoped stubs here
are local type-audit inputs, not claimed to be accepted API formal_statement.
"""
import collections,json,re,subprocess,sys,traceback
from pathlib import Path
facts=Path(sys.argv[1]); report=Path(sys.argv[2]); report.mkdir(parents=True,exist_ok=True)
plan=json.loads((report/"plan.json").read_text())
rows=[json.loads(l) for l in (facts/"decl_graph.jsonl").read_text().splitlines() if l.strip()]
graph={r["name"]:r for r in rows}
modules=sorted({r["module"] for r in rows})
byuser=collections.defaultdict(list)
for r in rows:byuser[r["userName"]].append(r)
nodes={n["name"]:n for n in plan["nodes"]}
assert len(nodes)==193
definitions=collections.defaultdict(set)
for m,i in plan["definition_command_ids"]:definitions[m].add(i)
sources={};commands={};refs={};members=collections.defaultdict(list);project_imports={};external_imports={}
for m in modules:
    data=Path(*m.split(".")).with_suffix(".lean").read_bytes()
    sources[m]=data
    fs=[json.loads(l) for l in (facts/"sketch"/(m+".jsonl")).read_text().splitlines() if l.strip()]
    commands[m]=[f for f in fs if f["kind"]=="decl"]
    refs[m]=[f for f in fs if f["kind"]=="ref"]
    imports=re.findall(r"(?m)^(?:public )?import ([A-Za-z0-9_.]+)[ \t]*$",data.decode())
    project_imports[m]=set(imports)&set(modules)
    external_imports[m]=set(imports)-set(modules)
    for r in rows:
        if r["module"]!=m or not r["startLine"]:continue
        hits=[i for i,f in enumerate(commands[m]) if f["declStart"]["line"]<=r["startLine"]<=f["declEnd"]["line"]]
        if len(hits)==1:members[m,hits[0]].append(r)
order=[];remaining=set(modules)
while remaining:
    ready=sorted(m for m in remaining if project_imports[m]<=set(order))
    assert ready,remaining
    order+=ready;remaining-=set(ready)
ancestors={}
for m in order:ancestors[m]={m}|set().union(*(ancestors[d] for d in project_imports[m]))
def slug(n):return n.replace(".","_")
def defmod(m):return "Definitions.Def_FourCubesMinimum_"+slug(m)
def thm(n):return "Theorems.Thm_"+slug(n)
def sol(n):return "Solutions.Sol_"+slug(n)
def dump(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
def bounds(f):return f["declStart"]["offset"],f["declEnd"]["offset"]
def resolve(n,m):
    if n in graph:return graph[n]
    if n.startswith("_private."):
        candidates=[r for u,rs in byuser.items() if n.endswith("."+u) for r in rs if r["module"]==m]
        if len(candidates)==1:return candidates[0]
    return None
# Expose definition-side privates, with compiler-range renames only where
# exposing the short user name would collide. Keep all proof-only privates.
defmembers=[r for m,ids in definitions.items() for i in ids for r in members[m,i]]
names=collections.Counter(r["userName"] for r in defmembers)
public_names={r["userName"] for r in rows if not r["isPrivate"]}
renames={}
for m,ids in definitions.items():
    for i in ids:
        f=commands[m][i]
        if not f["privateTok"]:continue
        rs=[r for r in members[m,i] if r["isPrivate"] and f["nameText"] and (r["userName"]==f["nameText"] or r["userName"].endswith("."+f["nameText"]))]
        if len(rs)==1:
            r=rs[0]
            if names[r["userName"]]>1 or r["userName"] in public_names:
                suffix="p2m_"+slug(m)+"_"+f["nameText"].replace(".","_")
                renames[r["name"]]=suffix
dump(report/"private-rename-map.json",renames)
# Transport only constants whose private declaration is actually exposed by
# a definition bundle. Never normalize arbitrary private names by spelling.
exposed={}
for m,ids in definitions.items():
    for i in ids:
        f=commands[m][i]
        if not f["privateTok"]:continue
        for r in members[m,i]:
            if not r["isPrivate"] or not f["nameText"]:continue
            if r["userName"]!=f["nameText"] and not r["userName"].endswith("."+f["nameText"]):continue
            n=r["userName"]
            if r["name"] in renames:n=n.rsplit(".",1)[0]+"."+renames[r["name"]]
            exposed[r["name"]]=n
assert len(set(exposed.values()))==len(exposed),("non-injective exposed name map",exposed)
dump(report/"exposed-constant-map.json",exposed)
type_support=Path("prove2me/TypeAuditSupport.lean").read_text(encoding="utf-8")
def canonical_type(obj,constant_map):
    universe={name:i for i,name in enumerate(obj["levels"])}
    assert len(universe)==len(obj["levels"])
    def walk(x):
        if not isinstance(x,list):return x
        if not x:return x
        tag=x[0]
        if tag in ("fvar","mvar","levelMVar"):
            raise ValueError(("open kernel expression",x))
        if tag=="param":return [tag,universe[x[1]]]
        if tag in ("const","proj"):return [tag,constant_map.get(x[1],x[1])]+[walk(y) for y in x[2:]]
        return [walk(y) for y in x]
    return {"level_count":len(universe),"type":walk(obj["type"])}
def type_check_source(module,name,output):
    return ("import "+module+"\n"+type_support+"\nset_option pp.fullNames true\nset_option pp.universes true\n#check "+name+"\n"
            +"open Lean Meta in\nrun_meta do\n  let ci ← getConstInfo "+chr(96)+name+"\n"
            +"  let data ← P2MTypeAudit.constTypeAuditJson ci\n"
            +"  IO.FS.writeFile "+json.dumps(str(output))+" data.compress\n")
def apply(data,edits):
    # Deduplicate identical oracle references and reject overlapping edits.
    end=len(data)
    for a,b,s in sorted(set(edits),reverse=True):
        assert 0<=a<=b<=end,("overlapping edit",a,b,end)
        data=data[:a]+s+data[b:];end=a
    return data
def binding(m,i,n):
    f=commands[m][i];a,b=bounds(f);v=f["valStart"]["offset"] if f["valStart"] else b
    hits=set()
    for rr in refs[m]:
        x,y=rr["start"]["offset"],rr["end"]["offset"]
        if not (a<=x<=y<=v):continue
        r=resolve(rr["const"],m)
        if r and r["name"]==n and sources[m][x:y].decode()==f["nameText"]:hits.add((x,y))
    assert len(hits)==1,("binding",m,i,n,hits)
    return hits.pop()
def strip_headers(s):
    # Strip only initial module-system marker; all declaration scopes retained.
    s=re.sub(r"(?m)^module[ \t]*\n","",s,count=1)
    s=re.sub(r"(?m)^public section[ \t]*\n","",s)
    return re.sub(r"(?m)^(?:public )?import [A-Za-z0-9_.]+[ \t]*\n","",s)
def skeleton(m,keep,mode,target=None):
    data=sources[m];edits=[]
    for i,f in enumerate(commands[m]):
        a,b=bounds(f)
        # A local instance declaration has no exported instance registration:
        # importing the bundle alone does not restore the original section.
        # Name the original anonymous proof once and register that same
        # constant locally at the compiler-recorded source position.
        if m=="FourCubes.MinimumGcdTable" and f["declStart"]["line"]==168:
            assert data[a:b].decode()=="local instance : Fact (Nat.Prime 43) := ⟨by decide⟩"
            name="instFactPrimeOfNatNat_fourCubes"
            assert [r["name"] for r in members[m,i]]==["FourCubes.Minimum."+name]
            if mode=="def":
                assert i in keep
                pos=a+len(b"local instance")
                edits.append((pos,pos,(" "+name).encode()))
            else:
                assert i not in keep
                edits.append((a,b,("attribute [local instance] FourCubes.Minimum."+name).encode()))
            continue
        if i not in keep:edits.append((a,b,b""));continue
        if mode=="def" and f["privateTok"]:
            tok=f["privateTok"];edits.append((tok["start"]["offset"],tok["end"]["offset"],b""))
        if mode in ("solution","replay") and (target is None or i!=target["command"]):
            # Proof-only public helpers are private to this generated file,
            # preventing repeated helpers in imported replay modules.
            if not f["privateTok"]:
                rs=[r for r in members[m,i] if r["kind"]=="theorem" and f["nameText"] and (r["userName"]==f["nameText"] or r["userName"].endswith("."+f["nameText"]))]
                assert len(rs)==1,("helper binder",m,i)
                x,y=binding(m,i,rs[0]["name"])
                prefix=next((t for t in (b"theorem ",b"lemma ") if data[x-len(t):x]==t),None)
                assert prefix,("helper keyword",m,i,data[max(a,x-32):x])
                edits.append((x-len(prefix),x-len(prefix),b"private "))
        if target and i==target["command"]:
            if mode=="solution":
                x,y=binding(m,i,target["name"]);edits.append((x,y,b"_root_.solution"))
            if mode=="stub":
                v=f["valStart"]["offset"];assert data[v:v+2]==b":="
                edits.append((v,b,b":= by sorry"))
        # Only references inside preserved text; stub bodies are removed.
        limit=f["valStart"]["offset"] if mode=="stub" and target and i==target["command"] else b
        for rr in refs[m]:
            x,y=rr["start"]["offset"],rr["end"]["offset"]
            if not a<=x<=y<=limit:continue
            r=resolve(rr["const"],m)
            if not r or r["name"] not in renames:continue
            raw=data[x:y].decode()
            # Replace an exact compiler-recorded reference, including binding.
            # Refuse projection or composite syntax rather than guess.
            short=r["userName"].split(".")[-1]
            assert raw==short or raw==r["userName"] or raw=="_root_."+r["userName"],("rename range",m,raw,r["userName"])
            edits.append((x,y,renames[r["name"]].encode()))
    # Scope commands (variable, local notation, attribute, include, etc.)
    # are intentionally preserved by skeleton subtraction, but are outside
    # the declaration spans. Rename their compiler-recorded references too.
    spans=[bounds(f) for f in commands[m]]
    for rr in refs[m]:
        x,y=rr["start"]["offset"],rr["end"]["offset"]
        if any(a<=x and y<=b for a,b in spans):continue
        r=resolve(rr["const"],m)
        if not r or r["name"] not in renames:continue
        raw=data[x:y].decode()
        short=r["userName"].split(".")[-1]
        assert raw==short or raw==r["userName"] or raw=="_root_."+r["userName"],("scope rename range",m,raw,r["userName"])
        edits.append((x,y,renames[r["name"]].encode()))
    return strip_headers(apply(data,edits).decode())
def header(ms,ds,children=()):
    imps=sorted(set().union(*(external_imports[m] for m in ms)))
    imps += [defmod(m) for m in order if m in ds]
    imps += [thm(n) for n in sorted(children)]
    assert not set(imps)&set(modules),"original project import leaked"
    return "".join("import "+m+"\n" for m in dict.fromkeys(imps))+"\n"
def scoped(s):
    return "\nsection\n"+s+"\nend\n"
def write(mod,code):
    p=Path(*mod.split(".")).with_suffix(".lean");p.parent.mkdir(parents=True,exist_ok=True);p.write_text(code,encoding="utf-8");return p
def run(cmd,log):
    r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf-8")
    log.parent.mkdir(parents=True,exist_ok=True);log.write_text(r.stdout,encoding="utf-8")
    if r.returncode:
        print(r.stdout[:5000],flush=True)
        if len(r.stdout)>5000:print(r.stdout[-7000:],flush=True)
        raise RuntimeError(("command failed",cmd,r.returncode))
    return r.stdout
def compile(mod,p,log):
    out=Path(".lake/build/lib/lean",*mod.split(".")).with_suffix(".olean");out.parent.mkdir(parents=True,exist_ok=True)
    run(["lake","env","lean","-o",str(out),str(p)],log)
def remove(mod):
    Path(".lake/build/lib/lean",*mod.split(".")).with_suffix(".olean").unlink(missing_ok=True)
def check_axioms(text,name):
    m=re.search(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",text)
    if m: actual={x.strip() for x in m[1].split(",") if x.strip()}
    else:
        assert "'"+name+"' does not depend on any axioms" in text,(name,text)
        actual=set()
    assert actual<={"propext","Classical.choice","Quot.sound"},(name,actual)
    return sorted(actual)
defs_ok=set();passed=set();defresults=[];results=[]
def save():
    dump(report/"definitions-results.json",defresults);dump(report/"node-results.json",results)
    dump(report/"general-summary.json",{"definition_modules":len(definitions),"definition_passed":len(defs_ok),"definition_failed":sum(r["status"]=="failed" for r in defresults),"definition_blocked":sum(r["status"]=="blocked" for r in defresults),"nodes":len(nodes),"passed":len(passed),"failed":sum(r["status"]=="failed" for r in results),"blocked":sum(r["status"]=="blocked" for r in results),"private":True,"platform_submitted":False})
# Candidate definitions compile independently in import order. No theorem stub imports.
for m in order:
    if m not in definitions:continue
    ds=(ancestors[m]-{m})&set(definitions)
    d=report/"definition-bundles"/slug(m);d.mkdir(parents=True,exist_ok=True)
    if ds-defs_ok:
        defresults.append({"module":m,"status":"blocked","blocked_by":sorted(ds-defs_ok)})
        print("DEF_BLOCKED",m,flush=True);save();continue
    try:
        code=header(ancestors[m],ds)+skeleton(m,definitions[m],"def")
        (d/"definition.lean").write_text(code)
        compile(defmod(m),write(defmod(m),code),d/"compile.log")
        # Every retained primary declaration is checked in the proved bundle.
        check_names=[]
        for i in sorted(definitions[m]):
            f=commands[m][i]
            for r in members[m,i]:
                if not f["nameText"] or not (r["userName"]==f["nameText"] or r["userName"].endswith("."+f["nameText"])):continue
                n=r["userName"]
                if r["name"] in renames:n=n.rsplit(".",1)[0]+"."+renames[r["name"]]
                check_names.append(n)
        if m=="FourCubes.MinimumGcdTable":check_names.append("FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes")
        check_names=sorted(set(check_names))
        a=d/"axioms.lean";a.write_text("import "+defmod(m)+"\n"+"".join("#print axioms "+n+"\n" for n in check_names))
        log=run(["lake","env","lean",str(a)],d/"axioms.log")
        for n in check_names:check_axioms(log,n)
        defs_ok.add(m);defresults.append({"module":m,"status":"passed","audited_names":len(check_names)})
        print("DEF_PASS",m,len(check_names),flush=True)
    except Exception as e:
        remove(defmod(m));defresults.append({"module":m,"status":"failed","error":str(e),"traceback":traceback.format_exc()})
        print("DEF_FAIL",m,str(e),flush=True)
    save()
def node_replay(n):
    name=n["name"];m=n["module"];d=report/"general-nodes"/slug(name);d.mkdir(parents=True,exist_ok=True)
    helpers=collections.defaultdict(set)
    for mm,i in n["inline_commands"]:helpers[mm].add(i)
    used={m}|set(helpers)
    ms=set().union(*(ancestors[a] for a in used))
    ds=ms&set(definitions)
    missing_defs=ds-defs_ok;missing=set(n["children"])-passed
    if missing_defs or missing:
        return {"name":name,"status":"blocked","definitions":sorted(missing_defs),"children":sorted(missing)}
    pre=header(ms,ds,n["children"])
    # Stub compiled in original scope, for local type comparison only.
    stub=pre+skeleton(m,{n["command"]},"stub",n)
    codes={"stub":stub}
    for mode in ("solution","replay"):
        parts=[]
        for mm in order:
            if mm not in used:continue
            keep=helpers[mm]|({n["command"]} if mm==m else set())
            parts.append(scoped(skeleton(mm,keep,mode,n if mm==m else None)))
        codes[mode]=pre+"".join(parts)
    for key,code in codes.items():(d/(key+".lean")).write_text(code)
    compile(thm(name),write(thm(name),stub),d/"stub-compile.log")
    orig=d/"original-check.lean";orig.write_text(type_check_source(m,name,d/"original-kernel-type.json"),encoding="utf-8")
    stage=d/"staged-check.lean";stage.write_text(type_check_source(thm(name),name,d/"staged-kernel-type.json"),encoding="utf-8")
    o=run(["lake","env","lean",str(orig)],d/"original-type.txt").strip()
    s=run(["lake","env","lean",str(stage)],d/"staged-type.txt").strip()
    original_type=json.loads((d/"original-kernel-type.json").read_text())
    staged_type=json.loads((d/"staged-kernel-type.json").read_text())
    original_canonical=canonical_type(original_type,exposed)
    staged_canonical=canonical_type(staged_type,{})
    dump(d/"original-canonical-type.json",original_canonical)
    dump(d/"staged-canonical-type.json",staged_canonical)
    # The sole additional equality is Lean's proof irrelevance, restricted
    # to kernel-confirmed theorem auxiliaries with equal transported types
    # AND equal application arguments. No name-only exemptions.
    oa={exposed.get(k,k):v for k,v in original_type["proof_aux"].items()}
    sa=staged_type["proof_aux"]
    proof_pairs=set()
    def same(x,y):
        if x==y:return True
        if not isinstance(x,list) or not isinstance(y,list) or len(x)!=len(y):return False
        if len(x)==3 and x[0]==y[0]=="const" and x[1]!=y[1]:
            a,b=x[1],y[1]
            if a not in oa or b not in sa or x[2]!=y[2]:return False
            if canonical_type(oa[a],exposed)!=canonical_type(sa[b],{}):return False
            proof_pairs.add((a,b))
            return True
        return all(same(a,b) for a,b in zip(x,y))
    assert original_canonical["level_count"]==staged_canonical["level_count"],("universe count differs",name)
    assert same(original_canonical["type"],staged_canonical["type"]),("original/staged kernel type differs after explicit name and proof-aux transport",name)
    dump(d/"type-comparison.json",{"kernel_structure":"identical under explicit name transport, alpha-renaming and checked proof irrelevance","proof_aux_pairs":sorted(proof_pairs),"pretty_printouts_equal":o==s})
    compile(sol(name),write(sol(name),codes["solution"]),d/"solution-compile.log")
    audit=d/"solution-audit.lean"
    audit.write_text("import "+thm(name)+"\nimport "+sol(name)+"\nopen Lean Meta in\nrun_meta do\n  let t ← getConstInfo "+chr(96)+name+"\n  let s ← getConstInfo "+chr(96)+"solution\n  unless (← isDefEq t.type s.type) do\n    throwError \"Solution and challenge types differ\"\n#print axioms solution\n")
    ax=check_axioms(run(["lake","env","lean",str(audit)],d/"solution-audit.log"),"solution")
    compile(thm(name),write(thm(name),codes["replay"]),d/"replay-compile.log")
    rp=d/"replay-audit.lean";rp.write_text("import "+thm(name)+"\n#print axioms "+name+"\n")
    rax=check_axioms(run(["lake","env","lean",str(rp)],d/"replay-audit.log"),name)
    return {"name":name,"status":"passed","type_printouts":"identical" if o==s else "different; kernel structure checked","kernel_type":"identical after explicit name and checked proof-aux transport","proof_aux_pairs":sorted(proof_pairs),"solution_type":"defeq","axioms":ax,"replay_axioms":rax,"original_project_imports":False}
# Check the three previously failing roots (and their complete prerequisite
# closure) first, without violating the planner's topological order.
priority={
    "FourCubes.Minimum.minimum_integral_pencil_common_degree_le",
    "FourCubes.Minimum.minimum_intersection_linear_shape",
    "FourCubes.Minimum.finite_minimum_cover_gcd_family",
}
assert priority<=nodes.keys()
todo=list(priority)
while todo:
    n=todo.pop()
    for c in nodes[n]["children"]:
        if c not in priority:priority.add(c);todo.append(c)
replay_order=[n for n in plan["upload_order"] if n in priority]+[n for n in plan["upload_order"] if n not in priority]
print("PRIORITY_NODE_COUNT",len(priority),flush=True)
for name in replay_order:
    try:
        r=node_replay(nodes[name])
        if r["status"]=="passed":passed.add(name)
        print("NODE_"+r["status"].upper(),name,flush=True)
    except Exception as e:
        remove(thm(name));remove(sol(name))
        r={"name":name,"status":"failed","error":str(e),"traceback":traceback.format_exc()}
        print("NODE_FAIL",name,str(e),flush=True)
    results.append(r);save()
print("GENERAL_SUMMARY", (report/"general-summary.json").read_text(),flush=True)
if len(passed)!=len(nodes) or len(defs_ok)!=len(definitions):raise SystemExit(1)
dump(report/"GENERAL_REPLAY_PASS.json",{"nodes":results,"definitions":defresults,"private":True,"platform_submitted":False})

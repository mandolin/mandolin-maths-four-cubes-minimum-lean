#!/usr/bin/env python3
"""Compiler-fact-driven minimum proof decomposition. Offline candidate only."""
import collections, json, re, sys
from pathlib import Path
ROOT=Path.cwd()
FACTS=Path(sys.argv[1])
OUT=Path(sys.argv[2])
OUT.mkdir(parents=True,exist_ok=True)
def load(p):
    return [json.loads(s) for s in p.read_text(encoding="utf-8").splitlines() if s.strip()]
def dump(p,x):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
rows=load(FACTS/"decl_graph.jsonl")
g={r["name"]:r for r in rows}
assert len(g)==len(rows)
target="FourCubesStatement.sharp_parameters"
modules=sorted({r["module"] for r in rows})
byuser=collections.defaultdict(list)
for r in rows: byuser[r["userName"]].append(r["name"])
def reach(names):
    seen=set(); todo=list(names)
    while todo:
        n=todo.pop()
        if n in seen: continue
        if n not in g: raise ValueError(("missing dependency",n))
        seen.add(n); r=g[n]
        todo+=r["typeDeps"]+r["valueDeps"]
        if r["kind"]=="inductive":
            todo += [a["name"] for a in rows if a["kind"]=="ctor" and a["name"].startswith(n+".")]
    return seen
reachable=reach([target]+[r["name"] for r in rows if r["isInstance"]])
src={}; fs={}; refs={}; cmds={}; owners={}; members=collections.defaultdict(list)
unowned=[]
for m in modules:
    src[m]=(ROOT.joinpath(*m.split(".")).with_suffix(".lean")).read_bytes()
    facts=load(FACTS/"sketch"/(m+".jsonl"))
    fs[m]=[f for f in facts if f["kind"]=="decl"]
    refs[m]=[f for f in facts if f["kind"]=="ref"]
    last=0
    for i,f in enumerate(fs[m]):
        a=f["declStart"]["offset"]; b=f["declEnd"]["offset"]
        assert last<=a<b<=len(src[m]),(m,i,a,b,last)
        last=b; cmds[m,i]=f
    for r in rows:
        if r["module"]!=m or not r["startLine"]: continue
        hits=[(m,i) for i,f in enumerate(fs[m]) if f["declStart"]["line"]<=r["startLine"]<=f["declEnd"]["line"]]
        if len(hits)==1:
            owners[r["name"]]=hits[0]; members[hits[0]].append(r)
        else: unowned.append({"name":r["name"],"module":m,"line":r["startLine"],"matches":len(hits)})
def resolve(n,m):
    if n in g: return n
    if n.startswith("_private."):
        candidates=[k for u,ns in byuser.items() if n.endswith("."+u) for k in ns if g[k]["module"]==m]
        if len(candidates)==1: return candidates[0]
    return None
def to_commands(names):
    done=set(); result=set(); todo=list(names)
    while todo:
        n=todo.pop()
        if n in done or n not in g: continue
        done.add(n)
        if n in owners: result.add(owners[n])
        else:
            r=g[n]; todo+=r["typeDeps"]+r["valueDeps"]
    return result
edges={}; typeedges={}
for k,f in cmds.items():
    m,i=k; names=set(); types=set()
    for r in members[k]:
        names.update(r["typeDeps"]+r["valueDeps"]); types.update(r["typeDeps"])
    a,b=f["declStart"]["offset"],f["declEnd"]["offset"]
    v=f["valStart"]["offset"] if f["valStart"] else b
    for rr in refs[m]:
        x,y=rr["start"]["offset"],rr["end"]["offset"]
        if a<=x<=y<=b:
            n=resolve(rr["const"],m)
            if n:
                names.add(n)
                if y<=v: types.add(n)
    edges[k]=to_commands(names)-{k}
    typeedges[k]=to_commands(types)-{k}
# The six public simp projection lemmas constitute the Eisenstein
# arithmetic API. Some are used by simp's environment extension rather
# than named references, so the dependency graph alone may omit them.
structural_names={"FourCubes.Eisenstein."+n for n in ("mul_re","mul_im","add_re","add_im","sub_re","sub_im")}
assert structural_names<=owners.keys()
structural={owners[n] for n in structural_names}
active=to_commands(reachable)|structural
# Closure includes explicit elaborator references, e.g. simp arguments.
todo=list(active)
while todo:
    k=todo.pop()
    for d in edges[k]-active:
        active.add(d); todo.append(d)
# Candidate boundaries. Structural commands remain indivisible.
defs={k for k in active if any(r["kind"]!="theorem" or r["isInstance"] for r in members[k])}|structural
# Every statement prerequisite is definition material; do not import theorem stubs into a definition.
for k in active: defs.update(typeedges[k])
todo=list(defs)
while todo:
    k=todo.pop()
    for d in edges[k]-defs:
        defs.add(d); todo.append(d)
users=collections.Counter(d for k in active for d in edges[k])
nodes={}; skipped=[]
for k in sorted(active-defs):
    f=cmds[k]
    th=[r for r in members[k] if r["kind"]=="theorem" and r["startLine"] and f["nameText"] and (r["userName"]==f["nameText"] or r["userName"].endswith("."+f["nameText"]))]
    if len(th)!=1 or not f["valStart"] or f["valKind"]!="simple":
        skipped.append({"command":list(k),"reason":"not a single simple theorem"}); continue
    r=th[0]; n=r["userName"]
    length=f["declEnd"]["line"]-f["valStart"]["line"]
    cross=any(d[0]!=k[0] and k in edges[d] for d in active)
    if r["isPrivate"] or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*",n): continue
    if n==target or length>40 or (length>10 and (cross or users[k]>=2 or f["docstring"])):
        nodes[k]=n
assert target in nodes.values(), "target unexpectedly embedded or unmapped"
def cuts(k):
    f=cmds[k]
    return f["declStart"]["offset"],f["declEnd"]["offset"]
def closure(k):
    inline=set(); children=set(); visited={k}; todo=list(edges[k])
    while todo:
        x=todo.pop()
        if x in visited: continue
        visited.add(x)
        if x in defs: continue
        if x in nodes: children.add(nodes[x]); continue
        inline.add(x); todo.extend(edges[x])
    return inline,children
plan=[]
for k,n in sorted(nodes.items()):
    inline,children=closure(k)
    f=cmds[k]
    plan.append({"name":n,"module":k[0],"command":k[1],"start":f["declStart"],"end":f["declEnd"],"valStart":f["valStart"],"children":sorted(children),"inline_commands":[list(x) for x in sorted(inline)]})
order=[]; remaining={p["name"]:set(p["children"]) for p in plan}
while remaining:
    ready=sorted(n for n,ds in remaining.items() if ds.issubset(order))
    if not ready: raise ValueError(("candidate node cycle",remaining))
    order+=ready
    for n in ready: del remaining[n]
result={"status":"candidate plan; not yet platform-validated","graph_declarations":len(rows),"reachable":len(reachable),"active_commands":len(active),"definition_commands":len(defs),"definition_modules":sorted({k[0] for k in defs}),"definition_command_ids":[list(x) for x in sorted(defs)],"candidate_nodes":len(plan),"nodes":plan,"upload_order":order,"unowned_spans":unowned,"unclassified_commands":skipped}
dump(OUT/"plan.json",result)
# Emit exact source slices for every selected node, preserving all original bytes.
# These are NOT standalone platform files: the next pass rebuilds each scope.
for p in plan:
    k=(p["module"],p["command"]); f=cmds[k]; a,b=cuts(k); v=f["valStart"]["offset"]
    assert a<v<b
    d=OUT/"slices"/p["name"].replace(".","_")
    d.mkdir(parents=True,exist_ok=True)
    (d/"original-command.lean").write_bytes(src[k[0]][a:b])
    (d/"statement-prefix.lean").write_bytes(src[k[0]][a:v])
    (d/"proof-body.lean").write_bytes(src[k[0]][v:b])
    dump(d/"dependencies.json",p)
print(json.dumps({k:v for k,v in result.items() if k not in ("nodes","upload_order","definition_command_ids","unowned_spans","unclassified_commands")},ensure_ascii=False))
print("unowned source spans:",len(unowned),"unclassified active commands:",len(skipped))

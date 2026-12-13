#!/usr/bin/env python3
"""Read-only Prove2Me catalog preflight; never create nodes or expose credentials."""
import json,os,re,sys,time,urllib.request,urllib.error,urllib.parse
from pathlib import Path
p=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
m=json.loads(p.read_text());env=m["environment"]
key=os.environ.get("PROVE2ME_API_KEY","").strip()
def save(r):
    (out/"catalog-preflight.json").write_text(json.dumps(r,indent=2,ensure_ascii=False)+"\n")
    print("CATALOG_PREFLIGHT",json.dumps({k:v for k,v in r.items() if k not in ("collisions","upstreams","failed_names")}))
if not key:
    save({"status":"SECRET_MISSING","private":True,"platform_submitted":False});sys.exit(0)
if not key.startswith("p2m_"):
    save({"status":"SECRET_FORMAT_UNEXPECTED","private":True,"platform_submitted":False});sys.exit(0)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs):return None
opener=urllib.request.build_opener(NoRedirect())
base="https://prove2.me/api/v1";token=None;refresh_at=0
def request(path,body=None,auth=True):
    headers={"Accept":"application/json"}
    if auth:headers["Authorization"]="Bearer "+token
    data=None
    if body is not None:
        headers["Content-Type"]="application/json";data=json.dumps(body).encode()
    try:
        with opener.open(urllib.request.Request(base+path,data=data,headers=headers),timeout=40) as r:return json.load(r)
    except urllib.error.HTTPError as e:raise RuntimeError("HTTP "+str(e.code)) from None
    except (urllib.error.URLError,TimeoutError):raise RuntimeError("network error") from None
def ensure_token():
    global token,refresh_at
    if token is None or time.monotonic()>=refresh_at:
        token=request("/agent/refresh",{"api_key":key},auth=False)["access_token"];refresh_at=time.monotonic()+2400
def get(path,params=None):
    ensure_token()
    return request(path+("?"+urllib.parse.urlencode(params) if params else ""))
r={"status":"STARTED","private":True,"platform_submitted":False,"checked":0,"collisions":[],"upstreams":[],"failed_names":[]}
try:
    envs=get("/environments")["environments"]
    r["environment_matches"]=sum(e.get("mathlib_rev")==env and e.get("toolchain") in ("leanprover/lean4:v4.33.1","v4.33.1") for e in envs)
    if r["environment_matches"]!=1:
        r["status"]="ENVIRONMENT_MISMATCH";save(r);sys.exit(0)
    for name,ident in m["upstream_theorems"].items():
        data=get("/theorems",{"theorem_name":name,"env":env,"limit":10})
        rows=[x for x in data.get("theorems",[]) if x.get("theorem_name")==name]
        verified=any(x.get("theorem_id")==ident and x.get("status")=="Proved" and x.get("mathlib_rev",env)==env for x in rows)
        r["upstreams"].append({"name":name,"expected_proved_node_found":verified})
    for item in m["items"]:
        kind,name=item["kind"],item["name"];field=kind+"_name";endpoint="/definitions" if kind=="definition" else "/theorems"
        try:
            data=get(endpoint,{field:name,"env":env,"include_deprecated":"true","limit":10})
            rows=data.get(endpoint[1:])
            if not isinstance(rows,list):raise RuntimeError("unexpected catalog schema")
            hits=[x for x in rows if x.get(field)==name]
            if hits:
                r["collisions"].append({"kind":kind,"name":name,"count":len(hits),"visibility":[x.get("visibility","unknown") for x in hits],"status":[x.get("status","unknown") for x in hits]})
            r["checked"]+=1
        except Exception as e:
            r["failed_names"].append({"kind":kind,"name":name,"category":type(e).__name__,"detail":str(e) if isinstance(e,RuntimeError) else "unexpected response"})
        if r["checked"]%25==0:save(r)
        time.sleep(0.18)
    r["status"]="COMPLETE_WITH_COLLISIONS" if r["collisions"] else "COMPLETE_NO_COLLISIONS"
    if r["failed_names"] or not all(x["expected_proved_node_found"] for x in r["upstreams"]):r["status"]="INCOMPLETE"
except Exception as e:
    r["status"]="AUTH_OR_API_UNAVAILABLE";r["error"]=str(e) if isinstance(e,RuntimeError) else type(e).__name__
save(r)

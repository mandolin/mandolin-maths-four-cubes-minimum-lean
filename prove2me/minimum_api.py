"""Private submission client reused from the previously accepted main-paper upload.
Pinned source 143029dd4a431ef78138f3fe0a8c34a99c7652b5; never retry a write automatically.
"""
import os,json,time,urllib.request,urllib.error,urllib.parse,uuid
from minimum_resume import require
BASE="https://prove2.me/api/v1"
ENV="0df444a360eaa60ab8c11dca51a86af692955474"
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kw):
        return None

class API:
    def __init__(self):
        self.key=os.environ.get("PROVE2ME_API_KEY","").strip()
        require(self.key.startswith("p2m_"),"Configure PROVE2ME_API_KEY as a GitHub secret")
        self.token=""
        self.expires=0
        self.opener=urllib.request.build_opener(NoRedirect())
    def call(self,path,method="GET",obj=None,body=None,content_type="application/json",auth=True):
        require(path.startswith("/") and not path.startswith("//"),"Invalid API path")
        # Never retry a POST: the server may have accepted it before an
        # interrupted response. GETs are safe to retry, including one token
        # refresh on HTTP 401.
        tries=4 if method=="GET" else 1
        label=path.split("?")[0].split("/")[1]
        refreshed=False
        if obj is not None: body=json.dumps(obj,ensure_ascii=False).encode()
        for attempt in range(tries):
            if auth and time.monotonic()>=self.expires:
                ans=self.call("/agent/refresh","POST",{"api_key":self.key},auth=False)
                self.token=ans["access_token"]
                self.expires=time.monotonic()+3000
            hdr={"Accept":"application/json"}
            if auth: hdr["Authorization"]="Bearer "+self.token
            if body is not None: hdr["Content-Type"]=content_type
            request=urllib.request.Request(BASE+path,data=body,headers=hdr,method=method)
            delay=5*(attempt+1)
            try:
                with self.opener.open(request,timeout=60) as res:
                    return json.loads(res.read(10_000_000))
            except urllib.error.HTTPError as exc:
                if method=="GET" and attempt+1<tries:
                    if exc.code==401 and auth and not refreshed:
                        self.expires=0
                        refreshed=True
                        continue
                    if exc.code in {429,500,502,503,504}:
                        retry=exc.headers.get("Retry-After","")
                        if retry.isdigit():delay=max(delay,min(int(retry),120))
                        time.sleep(delay)
                        continue
                # No raw response or private identifiers in public logs.
                raise RuntimeError(f"{method} /{label} returned HTTP {exc.code}; inspect account history before retrying a write") from None
            except (urllib.error.URLError,TimeoutError,json.JSONDecodeError):
                if method=="GET" and attempt+1<tries:
                    time.sleep(delay)
                    continue
                raise RuntimeError(f"{method} /{label} transport or response failure; reconcile history before retrying a write") from None
        raise RuntimeError("Read retry budget exhausted")
    def lookup(self,item):
        k=item["kind"]
        collection="definitions" if k=="definition" else "theorems"
        q=urllib.parse.urlencode({k+"_name":item["name"],"env":ENV,"include_deprecated":"true","limit":2})
        data=self.call("/"+collection+"?"+q)
        records=data[collection]
        require(isinstance(records,list) and len(records)<=1 and int(data["total"])==len(records),"Unexpected exact-name search response")
        require(all(x[k+"_name"]==item["name"] for x in records),"Exact-name search returned unrelated record")
        return records
    def proof(self,ident,solution,explanation):
        boundary="p2m"+uuid.uuid4().hex
        chunks=[]
        for k,v in {"theorem_id":ident,"proof_type":"prove","explanation":explanation}.items():
            chunks.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"{k}\"\r\n\r\n{v}\r\n".encode())
        chunks.append((f"--{boundary}\r\nContent-Disposition: form-data; name=\"file\"; filename=\"solution.lean\"\r\nContent-Type: text/plain\r\n\r\n"+solution+"\r\n").encode())
        chunks.append(f"--{boundary}--\r\n".encode())
        return self.call("/verify","POST",body=b"".join(chunks),content_type="multipart/form-data; boundary="+boundary)

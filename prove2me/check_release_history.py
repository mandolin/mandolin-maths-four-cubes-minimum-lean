#!/usr/bin/env python3
"""Conservative credential-pattern check for all reachable Git blobs.

No matching contents are printed. This is a screening check, not a guarantee
that a repository contains no confidential information. Review Actions logs
and artifacts independently before changing visibility.
"""
import re,subprocess,sys
patterns={
 "Prove2Me token-like": re.compile(rb"(?<![A-Za-z0-9_])p2m_[A-Za-z0-9_-]{20,}"),
 "GitHub token-like": re.compile(rb"(?<![A-Za-z0-9_])(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,})"),
 "JWT-like": re.compile(rb"eyJ[A-Za-z0-9_-]{12,}\.[A-Za-z0-9_-]{12,}\.[A-Za-z0-9_-]{16,}"),
 "private-key marker": re.compile(rb"-----BEGIN (?:RSA |EC |OPENSSH |DSA |ENCRYPTED )?PRIVATE KEY-----")
}
ids={}
for line in subprocess.check_output(["git","rev-list","--objects","--all"]).splitlines():
    fields=line.split(b" ",1);ids[fields[0]]=fields[1] if len(fields)>1 else b""
p=subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
counts={"objects":0,"blobs":0,"bytes":0,"potential_matches":0}
for oid in ids:
    p.stdin.write(oid+b"\n");p.stdin.flush()
    info=p.stdout.readline().split()
    if len(info)!=3:raise RuntimeError("Missing Git object")
    size=int(info[2]);data=p.stdout.read(size)
    if len(data)!=size or p.stdout.read(1)!=b"\n":raise RuntimeError("Incomplete Git object")
    counts["objects"]+=1
    if info[1]!=b"blob":continue
    counts["blobs"]+=1;counts["bytes"]+=size
    for label,regex in patterns.items():
        if label=="private-key marker" and ids[oid]==b"prove2me/check_release_history.py":continue
        for m in regex.finditer(data):
            # Generated Lean declaration names, not API keys.
            if label=="Prove2Me token-like" and m.group().startswith((b"p2m_FourCubes",b"p2m_POLY",b"p2m_TauCeti",b"p2m_proof_",b"p2m_ChebotarevBridge")):continue
            counts["potential_matches"]+=1
            print("REVIEW",label,oid.decode(),ids[oid].decode("utf-8","replace"))
p.stdin.close()
if p.wait()!=0:raise RuntimeError("git cat-file failed")
print("HISTORY_SCAN",counts)
sys.exit(bool(counts["potential_matches"]))

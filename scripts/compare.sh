#!/usr/bin/env bash
set -euo pipefail
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool" || { echo "Missing toolchain binary: $tool"; exit 1; }
done
python3 - "$prefix" <<'PY'
import json, pathlib, sys
cfg=json.loads(pathlib.Path("comparator.json").read_text())
cfg["external_kernels"]={"nanoda":[sys.argv[1]+"/bin/nanoda_bin"],"con-ron":[sys.argv[1]+"/bin/con-ron"]}
pathlib.Path("comparator-local.json").write_text(json.dumps(cfg, indent=2)+"\n")
PY
lake comparator --config comparator-local.json

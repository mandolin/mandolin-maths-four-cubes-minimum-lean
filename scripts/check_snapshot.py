"""Fast source checks for this project. Lean and Comparator check the proofs."""
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
def read(path):
    return (root / path).read_text(encoding="utf-8")

paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode().split("\0")
files = [p for p in paths if p.endswith(".lean")]
assert {"Solution.lean", "Challenge.lean", "FourCubes/MinimumStatement.lean"} <= set(files)
for path in files:
    assert not (root / path).is_symlink(), path
    src = read(path)
    lines = len(src.splitlines())
    assert lines <= 10000 and re.search(r"(?m)^module[ \t]*$", src), path
    if path == "Challenge.lean":
        assert lines <= 1000 and len(src.encode()) <= 102400
        assert len(re.findall(r"\bsorry\b", src)) == 1
        assert all(x.startswith("Mathlib.") for x in re.findall(r"(?m)^(?:public )?import (\S+)", src))
    else:
        assert not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom)\b", src), path

def definitions(path):
    s = read(path)
    start = s.index("def IsSolution ")
    stop = s.index("\n\n", s.index("def SharpParameters "))
    return s[start:stop]

assert definitions("Challenge.lean") == definitions("Solution.lean") == definitions("FourCubes/MinimumStatement.lean")
cfg = json.loads(read("comparator.json"))
assert cfg["challenge_module"] == "Challenge" and cfg["solution_module"] == "Solution"
assert cfg["theorem_names"] == ["FourCubesMinimum.Palomar.sharp_parameters"]
assert set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
assert cfg["theorem_names"][0] in read("formalization.yaml")
assert (root / "LICENSE").is_file()
for package in json.loads(read("lake-manifest.json"))["packages"]:
    assert package["type"] == "git" and re.fullmatch("[0-9a-f]{40}", package["rev"]), package["name"]
print(f"Checked {len(files)} Lean sources, the four definitions, target and dependency pins.")

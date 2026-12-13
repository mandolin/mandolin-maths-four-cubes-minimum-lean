"""Prepare Prove2Me source facts and check the two platform imports locally."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".lake" / "prove2me"
WORKSPACE_REV = "dfbaf3535e0970a4fef6a3cc3512b9d8dc13919a"
FORMALPEDIA_REV = "443f628675ee442cbe34f49cfd2c17e52e76594e"
WORKSPACE = f"https://raw.githubusercontent.com/prove2me/prove2me_workspace/{WORKSPACE_REV}/scripts"
FORMALPEDIA = f"https://raw.githubusercontent.com/prove2me/formalpedia/{FORMALPEDIA_REV}/envs/0df444a"
UPSTREAM = (
    "hex_04/hex_e0/Thm_TauCeti_tendsto_primeCount_univ_atTop",
    "hex_54/hex_98/Thm_NumberField_Chebotarev_hasNaturalDensity_frobeniusPrimeSet",
)
TARGET = "FourCubesStatement.sharp_parameters"


def fetch(url):
    with urlopen(url, timeout=35) as response:
        return response.read().decode("utf-8")


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def lean(*args, facts=None):
    command = ["lake", "env", "lean", *map(str, args)]
    if facts is None:
        subprocess.run(command, cwd=ROOT, check=True)
        return
    result = subprocess.run(command, cwd=ROOT, capture_output=True, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(result.stderr or result.stdout)
    rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    if not any(row["kind"] == "decl" for row in rows):
        raise ValueError(f"No Lean declaration facts for {facts}")
    write(facts, result.stdout)


def extract_graph():
    source = fetch(f"{WORKSPACE}/extract_decl_graph.lean")
    source = source.replace("import SumSquares", "import FourCubes.MinimumHilbertPrime")
    source = source.replace(
        "let projPrefix := \x60SumSquares",
        "let projectPrefixes : List Name := [\x60FourCubes, \x60POLY, \x60TauCeti, \x60ChebotarevBridge]",
    )
    source = source.replace("projPrefix.isPrefixOf m", "projectPrefixes.any (fun pref => pref.isPrefixOf m)")
    source = source.replace('writeFile "decl_graph.jsonl"', 'writeFile ".lake/prove2me/decl_graph.jsonl"')
    path = CACHE / "ExtractDeclGraph.lean"
    write(path, source)
    lean(path)
    plan()


def plan():
    graph = CACHE / "decl_graph.jsonl"
    rows = [json.loads(row) for row in graph.read_text(encoding="utf-8").splitlines()]
    by_name = {row["name"]: row for row in rows}
    pending = [TARGET, *(row["name"] for row in rows if row["isInstance"])]
    reachable = set()
    while pending:
        name = pending.pop()
        if name in reachable:
            continue
        reachable.add(name)
        row = by_name[name]
        pending.extend(row["typeDeps"] + row["valueDeps"])
        if row["kind"] == "inductive":
            pending.extend(r["name"] for r in rows
                           if r["kind"] == "ctor" and r["name"].startswith(name + "."))
    modules = sorted({row["module"] for row in rows})
    write(CACHE / "plan.json", json.dumps({
        "target": TARGET,
        "declaration_count": len(rows),
        "reachable_with_instances": len(reachable),
        "source_modules": modules,
        "source_declarations": sorted(name for name in reachable if by_name[name]["startLine"]),
    }, indent=2, ensure_ascii=False) + "\n")
    print(f"Planned {len(modules)} modules; {len(reachable)} reachable declarations with instance roots.")


def sketch(modules):
    if not modules:
        modules = json.loads((CACHE / "plan.json").read_text(encoding="utf-8"))["source_modules"]
    oracle = CACHE / "extract_sketch_info.lean"
    if not oracle.is_file():
        write(oracle, fetch(f"{WORKSPACE}/extract_sketch_info.lean"))
    for module in modules:
        source = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
        facts = CACHE / "sketch" / (module + ".jsonl")
        if facts.is_file() and facts.stat().st_mtime_ns >= source.stat().st_mtime_ns:
            continue
        print(module, flush=True)
        lean("--run", oracle, source, facts=facts)


def compile_module(path):
    relative = path.relative_to(ROOT)
    artifact = ROOT / ".lake" / "build" / "lib" / "lean" / relative.with_suffix(".olean")
    artifact.parent.mkdir(parents=True, exist_ok=True)
    lean("-o", artifact, path)


def statement():
    data = json.loads((ROOT / "prove2me" / "target.json").read_text(encoding="utf-8"))
    target = data["problems"][0]
    source = (ROOT / "FourCubes" / "MinimumStatement.lean").read_text(encoding="utf-8")
    header, body = source.split("\npublic section\n", 1)
    if not header.startswith("module\n"):
        raise ValueError("Unexpected source statement module header")
    code = header.removeprefix("module\n").replace("public import ", "import ").strip()
    code += "\n\nset_option autoImplicit false\n" + body
    name = "FourCubesMinimum_Statement"
    path = ROOT / "Definitions" / ("Def_" + name + ".lean")
    write(path, code)
    compile_module(path)
    write(CACHE / "statement-definition.json", json.dumps({
        "env": data["env"],
        "private": data["private"],
        "definition_name": name,
        "definition_title": "Polynomial covers of the four-cube equation",
        "definition": code,
        "natural_language_statement": (
            "Definitions of the ordered four-cube solution set, primitive points, and finite "
            "polynomial covers that take integer values at all integer inputs. A cover may "
            "reach each target up to output permutation."
        ),
        "source": target["source"],
        "tags": target["tags"],
    }, indent=2, ensure_ascii=False) + "\n")
    path = ROOT / "Theorems" / ("Thm_" + target["theorem_name"].replace(".", "_") + ".lean")
    write(path, target["preamble"] + "\n\n" + target["formal_statement"] + "\n")
    compile_module(path)


def smoke():
    for entry in UPSTREAM:
        source = fetch(f"{FORMALPEDIA}/Theorems/{entry}.lean")
        if "-- status  : Proved" not in source:
            raise ValueError(f"{entry} is not marked Proved in the pinned snapshot")
        name = entry.rsplit("/", 1)[-1]
        path = ROOT / "Theorems" / (name + ".lean")
        write(path, source)
        compile_module(path)
    payload = CACHE / "Solution.lean"
    shutil.copyfile(ROOT / "Prove2MeSolution.lean.in", payload)
    lean(payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=("graph", "plan", "sketch", "smoke", "statement"))
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args()
    if args.stage == "sketch":
        sketch(args.modules)
    elif args.modules:
        parser.error("module names are supported only by sketch")
    else:
        {"graph": extract_graph, "plan": plan, "smoke": smoke, "statement": statement}[args.stage]()


if __name__ == "__main__":
    main()

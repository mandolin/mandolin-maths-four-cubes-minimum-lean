"""Fetch the pinned Prove2Me definitions and accepted proofs for local replay."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import time
from urllib.request import urlopen


REVISION = "443f628675ee442cbe34f49cfd2c17e52e76594e"
BASE_URL = f"https://raw.githubusercontent.com/prove2me/formalpedia/{REVISION}/envs/0df444a"
ROOTS = (
    "Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity",
    "Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet",
    "Theorems.hex_04.hex_e0.Thm_TauCeti_tendsto_primeCount_univ_atTop",
)
DEPENDENCY = re.compile(r"^import ((?:Theorems|Definitions)(?:\.[A-Za-z0-9_]+)+)[ \t]*$", re.M)
PROOF_NAME = re.compile(r"^-- Prove2me \| solution \d+ for ([A-Za-z0-9_.']+)$", re.M)


def download(path):
    for attempt in range(4):
        try:
            with urlopen(f"{BASE_URL}/{path}", timeout=30) as response:
                return response.read().decode("utf-8")
        except OSError:
            if attempt == 3:
                raise
            time.sleep(1 + attempt)


def imports_for(directory, module):
    path = Path(*module.split(".")).with_suffix(".lean")
    target = directory / path
    if target.is_file():
        return DEPENDENCY.findall(target.read_text(encoding="utf-8"))
    remote = path.as_posix()
    if module.startswith("Theorems."):
        remote = remote.replace("Theorems/", "Solutions/", 1).replace("/Thm_", "/Sol_")
    source = download(remote)
    if module.startswith("Theorems."):
        name = PROOF_NAME.search(source)
        if not name or "-- status  : ACCEPTED" not in source:
            raise ValueError(f"{module} has no accepted proof at the pinned revision")
        source, count = re.subn(
            r"\b(theorem|lemma) solution(?=\W)",
            lambda match: f"{match[1]} _root_.{name[1]}",
            source,
            count=1,
        )
        if count != 1:
            raise ValueError(f"{module} has no solution declaration")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(source, encoding="utf-8", newline="\n")
    return DEPENDENCY.findall(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parent)
    directory = parser.parse_args().directory.resolve()
    if not (directory / "lakefile.toml").is_file():
        parser.error("--directory must point to the Lean project")
    visited = set()
    frontier = set(ROOTS)
    with ThreadPoolExecutor(max_workers=8) as pool:
        while frontier:
            visited.update(frontier)
            results = pool.map(lambda module: imports_for(directory, module), sorted(frontier))
            frontier = {dependency for imports in results for dependency in imports} - visited
    print(f"Located {len(visited)} upstream modules at {REVISION}")


if __name__ == "__main__":
    main()

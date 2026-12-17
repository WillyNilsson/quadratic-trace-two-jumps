"""Check the frozen quadratic trace sources and run the local Lean audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="Run offline checks, without Lean")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    os.chdir(root)
    registry = json.loads(Path("theorems.json").read_text(encoding="utf-8"))
    rows = registry["theorems"]
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    sources = {}
    files = {f for lib in ("Extensions", "FixedQuery", "OAI") for f in Path(lib).rglob("*.lean")}

    def visit(name):
        if name in sources:
            return
        path = Path(*name.split(".")).with_suffix(".lean")
        require(path in files, f"Missing {path}")
        content = path.read_text(encoding="utf-8")
        sources[name] = hashlib.sha256(content.encode()).hexdigest()
        for line in content.splitlines():
            if line.startswith(("import Extensions.", "import FixedQuery.", "import OAI.")):
                visit(line.split()[1])

    visit("Extensions.Degree")
    require(sources == registry["sources"], "Import closure or normalized source hashes changed")
    require(len(files) == len(sources) == 145, "Unexpected source count")
    require(len({r["name"] for r in rows}) == len(rows) == 480, "Unexpected inventory")
    require(all(set(r["axioms"]) <= allowed for r in rows), "Unexpected axiom in inventory")
    require({r["module"] for r in rows} == {s for s in sources if s.startswith("Extensions.")},
            "Extension inventory coverage mismatch")
    subprocess.run([sys.executable, "-I", "-S", "-B", "vendor/check.py"], check=True)
    print("Source checks passed for 145 modules and the inventory of 480 public theorems.", flush=True)
    if args.sources_only:
        print("Source checks only. No Lean build or kernel replay was requested.")
        return
    subprocess.run(["lake", "build"], check=True)
    output = subprocess.check_output(
        ["lake", "env", "lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true", "Audit.lean"],
        encoding="utf-8",
    ).splitlines()
    actual = [json.loads(line[6:]) for line in output if line.startswith("AUDIT ")]
    require("TOTAL 480" in output and sorted(actual, key=lambda x: (x["module"], x["name"])) == rows,
            "The Lean audit disagrees with the theorem names, types or axiom inventory")
    subprocess.run(["lake", "env", "leanchecker", "--fresh", "-v", "Extensions.Degree"], check=True)
    print("Lean build, declaration audit and fresh kernel replay passed.")


if __name__ == "__main__":
    main()

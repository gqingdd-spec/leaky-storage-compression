"""Rebuild the proof modules in dependency order with the project's Lake environment."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = (
    "Trajectory", "Minimum", "Identifiability", "Critical", "Reset", "LowerBound",
    "Fleet", "GreedyMatrix", "Search", "FastWeights", "GreedyFleet", "StorageTheorem",
)


def run(args):
    return subprocess.run(args, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")


def main():
    version = run(["lake", "env", "lean", "--version"])
    if version.returncode != 0:
        sys.exit(version.stderr or version.stdout)
    lib = Path(".lake/build/lib")
    (ROOT / lib).mkdir(parents=True, exist_ok=True)
    record = {"toolchain": version.stdout.strip(), "mathlib": "v4.8.0", "modules": []}
    for name in MODULES:
        file = ROOT / f"{name}.lean"
        args = ["lake", "env", "lean", "-o", (lib / f"{name}.olean").as_posix(), file.name]
        result = run(args)
        source = file.read_bytes()
        flagged = re.findall(r"\b(?:sorry|admit|axiom)\b", source.decode("utf-8"))
        entry = {
            "file": file.name, "sha256": hashlib.sha256(source).hexdigest(), "command": args,
            "exitCode": result.returncode, "stdout": result.stdout, "stderr": result.stderr,
            "forbiddenTokens": flagged,
        }
        record["modules"].append(entry)
        passed = result.returncode == 0 and not flagged and "sorryAx" not in result.stdout
        print(f"{name}: {'PASS' if passed else 'FAIL'}", flush=True)
        if not passed:
            print(result.stdout, result.stderr, file=sys.stderr)
            break
    record["passed"] = passed and len(record["modules"]) == len(MODULES)
    results = ROOT / "results"
    results.mkdir(exist_ok=True)
    (results / "lean-checks.json").write_bytes(
        (json.dumps(record, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    )
    return int(not record["passed"])


if __name__ == "__main__":
    sys.exit(main())

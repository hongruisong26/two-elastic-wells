"""Build and audit the v1 formalization with Lake. Requires Python 3.10+."""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

LEAN = Path(__file__).resolve().parents[1] / "Lean"
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MAIN = "Elastic.Verified.full"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def check_sources():
    manifest = (LEAN.parent / "zenodo-v1.sha256").read_text(encoding="utf-8")
    entries = dict(line.split("  ", 1)[::-1] for line in manifest.splitlines())
    require(len(entries) == 200, "Expected the 200 archived project files")
    for name, digest in entries.items():
        path = LEAN.parent / name
        require(path.parent == LEAN and path.is_file(), f"Missing source: {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest.lower(),
                f"Source differs from the v1 checksum list: {name}")
    print("PASS: 200 project files match the archived v1 checksums", flush=True)


def lake(*args, capture=False):
    print("+ lake", *args, flush=True)
    result = subprocess.run(
        ["lake", *args], cwd=LEAN, text=True, encoding="utf-8",
        stdout=subprocess.PIPE if capture else None, stderr=subprocess.STDOUT,
    )
    if capture and result.returncode:
        print(result.stdout, file=sys.stderr)
    result.check_returncode()
    return result.stdout


def check_reports(source, output):
    targets = re.findall(r"^#print axioms (\S+)", source, re.M)
    require(len(set(targets)) == len(targets) == 786 and MAIN in targets,
            "Expected 786 distinct axiom queries including the main theorem")
    reports = re.findall(
        r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        output,
    )
    counts = Counter(name for name, _ in reports)
    require(counts == Counter(targets),
            f"Missing or repeated reports: {sorted(n for n in targets if counts[n] != 1)}. "
            f"Unexpected reports: {sorted(counts.keys() - set(targets))}")
    for name, values in reports:
        extra = {v.strip() for v in values.split(",") if v.strip()} - ALLOWED
        require(not extra, f"Unexpected axioms for {name}: {sorted(extra)}")
    status = f"Project dependency scan for {MAIN} passed"
    require(status in output, "Missing dependency scan")
    print(next(line for line in output.splitlines() if status in line))
    print(f"PASS: {len(reports)} axiom reports checked against {sorted(ALLOWED)}")


def check_replay(output):
    require("Modules: 191," in output and f"Replayed {MAIN}" in output
            and "PASS: project replay in the Lean kernel." in output,
            "Missing replay confirmation")
    match = re.search(r"Declarations: (\d+), eligible for kernel replay: (\d+)\.", output)
    require(match and int(match[1]) > 0 and match[1] == match[2],
            "Missing or incomplete declaration count")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-only", action="store_true", help="fetch dependencies and cache, then exit")
    args = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    check_sources()
    manifest = json.loads((LEAN / "lake-manifest.json").read_text(encoding="utf-8"))
    pins = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(pins.get("mathlib") == REV, "Unexpected mathlib revision")
    version = lake("env", "lean", "--version", capture=True)
    print(version.strip())
    require("version 4.36.0," in version, "Expected Lean 4.36.0")
    files = sorted(LEAN.glob("*.lean"))
    if args.fetch_only:
        modules = {m for f in files for m in re.findall(
            r"^import (Mathlib[.\w]*)\s*$", f.read_text(encoding="utf-8-sig"), re.M)}
        require(len(modules) == 82, "Check the direct mathlib imports against v1")
        lake("exe", "cache", "get", *sorted(modules))
        return
    source = (LEAN / "ElasticAudit.lean").read_text(encoding="utf-8")
    imports = re.findall(r"^import (Elastic\w+)\s*$", source, re.M)
    proofs = {f.stem for f in files} - {"ElasticAE", "ElasticRankDensity", "ElasticAudit", "Replay"}
    require(set(imports) == proofs and len(proofs) == len(imports) == 191,
            "Audit imports differ from the expected proof modules")
    lake("build", "ElasticAudit")
    # Re-elaborate the audit so cached build messages cannot substitute for fresh reports.
    audit = lake("env", "lean", "-DwarningAsError=true", "ElasticAudit.lean", capture=True)
    check_reports(source, audit)
    replay = lake("env", "lean", "-DwarningAsError=true", "--run", "Replay.lean", capture=True)
    print(replay.strip())
    check_replay(replay)


if __name__ == "__main__":
    main()

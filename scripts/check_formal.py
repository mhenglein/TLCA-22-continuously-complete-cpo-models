"""Check Peng's Scott library and our two closed-theory consequences."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

FORMAL = Path(__file__).resolve().parents[1] / "formal"
PIN = "f4a96633fa508340a7f4743853e9401095ad109d"
URL = "https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule.git"
VERSION = "4.36.0"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def audit(expected, report):
    if not {"Scott.incomplete", "Scott.Full.equation", "TLCA22.noBeta", "TLCA22.noBetaEta",
            "TLCA22.Direct.equation", "TLCA22.Direct.separate", "TLCA22.directFull"} <= expected.keys():
        raise ValueError("Missing principal theorem")
    for name, axioms in expected.items():
        tag = re.escape("'" + name + "'")
        m = re.search(tag + r" depends on axioms:\s*\[([^]]*)\]", report)
        actual = {a.strip() for a in m[1].split(",")} if m else (
            set() if re.search(tag + r" does not depend on any axioms", report) else None)
        if actual != set(axioms) or not set(axioms) <= ALLOWED:
            raise ValueError(f"Unexpected or absent axiom report for {name}: {actual}")


def check(root):
    def run(*args, **options):
        return subprocess.run(args, cwd=root, check=True, **options)

    def read(*args):
        return run(*args, stdout=subprocess.PIPE, text=True).stdout.strip()

    run("git", "clone", "--quiet", "--no-checkout", URL, ".")
    run("git", "checkout", "--quiet", "--detach", PIN)
    if read("git", "rev-parse", "HEAD") != PIN or read("git", "status", "--porcelain"):
        raise ValueError("Upstream revision mismatch or dirty tree")
    print("Peng", PIN, flush=True)
    for p in (root, FORMAL):
        if (p / "lean-toolchain").read_text().strip() != "leanprover/lean4:v" + VERSION:
            raise ValueError("Unexpected toolchain pin")
    version = read("lake", "env", "lean", "--version")
    if not re.match(r"Lean \(version " + re.escape(VERSION) + r"[,)]", version):
        raise ValueError(version)
    print(version, flush=True)
    imports = {m for p in (root / "Scott").glob("*.lean")
               for m in re.findall(r"^public import (Mathlib\.\S+)", p.read_text(), re.M)}
    run("lake", "exe", "cache", "get", *sorted(imports))
    run("lake", "build", "--wfail", "Scott")
    for entry in json.loads((root / "lake-manifest.json").read_text())["packages"]:
        path = root / ".lake/packages" / entry["name"]
        if read("git", "-C", path, "rev-parse", "HEAD") != entry["rev"]:
            raise ValueError(f"Dependency mismatch: {path.name}")
    if read("git", "status", "--porcelain"):
        raise ValueError("Upstream source changed")
    for source in ("Direct.lean", "Imports.lean", "TLCA22.lean", "AxiomAudit.lean"):
        shutil.copyfile(FORMAL / source, root / source)
    lean = ("lake", "env", "lean", "-DwarningAsError=true")
    run(*lean, "-o", ".lake/build/lib/lean/Direct.olean", "Direct.lean")
    run(*lean, "Imports.lean")
    run(*lean, "-o", ".lake/build/lib/lean/TLCA22.olean", "TLCA22.lean")
    report = read(*lean, "AxiomAudit.lean")
    print(report, flush=True)
    expected = json.loads((FORMAL / "audit.json").read_text())
    audit(expected, report)

    policy = json.loads((root / "nanoda.json").read_text())
    if (set(policy["permitted_axioms"]) != ALLOWED or
            policy["unpermitted_axiom_hard_error"] is not True):
        raise ValueError("Unexpected Nanoda policy")
    proof = root / "proof.ndjson"
    with proof.open("wb") as out:
        run("lake", "env", "leanexport", "TLCA22", "--", *expected, stdout=out)
    with proof.open("rb") as stream:
        print("Export SHA256", hashlib.file_digest(stream, "sha256").hexdigest(), flush=True)
    kernel = read("lake", "env", "leanchecker", "--from-export", proof)
    print(kernel, flush=True)
    with proof.open("rb") as stream:
        nano = run("lake", "env", "nanoda_bin", "nanoda.json", stdin=stream,
                   stdout=subprocess.PIPE, text=True).stdout
    print(nano, flush=True)
    if ("Lean default kernel accepts the solution" not in kernel or
            not re.search(r"Checked [1-9][0-9]* declarations with no errors", nano)):
        raise ValueError("Missing acceptance message")
    print(f"PASS: {len(expected)} exact axiom audits, Lean kernel and Nanoda")


if __name__ == "__main__":
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    with tempfile.TemporaryDirectory(prefix="TLCA-22-proof-") as tmp:
        check(Path(tmp))

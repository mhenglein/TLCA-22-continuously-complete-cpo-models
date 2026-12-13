# Trace checks, 13 December 2026

[Proof and limits](../../notes/22-vc.md) · Base 520a01f75f56f73fab1ef1416e8e81615e386f29

Run from the repository root using Python 3.12.5 and Lean 4.36.0 with the repository replay binaries on PATH. Use a fresh output directory.

```sh
python3.12 experiments/22-vc/check.py
out=$(mktemp -d)
cp standalone/TraceBound.lean standalone/nanoda.json "$out/"
cd "$out"
export LEAN_PATH=.
lean -DwarningAsError=true -o TraceBound.olean TraceBound.lean
leanexport TraceBound -- TraceBound.valid TraceBound.obstruction TraceBound.split TraceBound.count TraceBound.treeCount > proof.ndjson
leanchecker --from-export proof.ndjson
nanoda_bin nanoda.json < proof.ndjson
```

PASS. Lean default kernel accepted. Nanoda checked 1,774 declarations without errors. SHA-256 for TraceBound.lean was `9b4f369e79b3844a98ce4e7fe005fc7bb4a9235f3b9e907601bc00afbb602828`. Export SHA-256 was `2b7bd89b495a9dc9cfccd36c96b45cacb0c79e12617f56ea01d47b15e5f429b8`.

The [Lean file](../../standalone/TraceBound.lean) imports Std. The first three theorems use propext only. They check inclusion by bitwise intersection, the top threshold by summing five bits, and trace properties over all 32 masks including top. The count theorem uses propext, Classical.choice and Quot.sound. It removes two entries per distinct listed trace. The tree theorem uses propext and Quot.sound. It bounds list length, so apply it to a duplicate-free enumeration for a distinct count. No classical assumptions beyond repository policy. These are isolated checks outside the shared audit. Product and threshold arguments are ordinary proofs.

The [set checker](../../experiments/22-vc/check.py) derives the table from cycle 0,1,4,3,2 and compares all masks to Lean. It tests the pentagon with zero to three additional bits (21, 43, 87, 175 proper outputs), sharp paired blocks at ranks 2 through 7 and two pentagons (483 outputs, no shattered seven, 256 leaves). It checks all comparable short inputs directly. Do not disable Python assertions.

Optional [discovery search](../../experiments/22-vc/find.py) used Python 3.9.6 and z3-solver 5.5.0.0 with a 15-second solver limit, no explicit seed. Run with arguments `4 5 plain` for a witness. All searches require every one-label complement and forbid shattering. At rank four and size five the solver returned UNSAT with the additional cap of 15 proper outputs (`4 5 sharp`) or failure of the two-per-trace criterion (`4 5 split`). At `4 6 split` it returned UNKNOWN. No negative solver answer is used as proof.

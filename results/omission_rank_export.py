"""Check that an incomplete leanexport with exit status zero cannot pass."""
from pathlib import Path
import runpy
import subprocess

root = Path(__file__).resolve().parents[1] / "standalone"
check_export = runpy.run_path(str(root / "check.py"))["check_export"]
prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=root, text=True).strip()
# No proof file is written. Import Init and request a deliberately absent name.
test = subprocess.run([Path(prefix) / "bin" / "leanexport", "Init", "--",
                       "Independent.OmissionWinners.iff_all"], cwd=root,
                      stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
print("Excluded module, exit status", test.returncode)
if test.returncode:
    print("The exporter rejected the incomplete environment.")
else:
    try:
        check_export(test.stderr)
    except ValueError as exc:
        assert "Independent.OmissionWinners.iff_all" in str(exc)
        print("The audit rejected the incomplete environment.")
    else:
        raise AssertionError("A missing root was allowed through the audit")
check_export(b"")
print("Empty diagnostic accepted.")

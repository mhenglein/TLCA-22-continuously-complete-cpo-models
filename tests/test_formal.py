import json
import unittest
from scripts.check_formal import audit, FORMAL


class AuditTests(unittest.TestCase):
    def setUp(self):
        self.roots = json.loads((FORMAL / "audit.json").read_text())
        self.report = "\n".join(
            f"'{n}' " + ("depends on axioms: [" + ", ".join(a) + "]" if a else
                        "does not depend on any axioms") for n, a in self.roots.items())

    def test_exact(self):
        audit(self.roots, self.report)
        names = [s.split()[-1] for s in (FORMAL / "AxiomAudit.lean").read_text().splitlines()
                 if s.startswith("#print axioms")]
        self.assertEqual(names, list(self.roots))

    def test_missing(self):
        with self.assertRaises(ValueError):
            audit(self.roots, self.report.replace("Scott.incomplete", "Other"))
        del self.roots["TLCA22.noBeta"]
        with self.assertRaises(ValueError):
            audit(self.roots, self.report)

    def test_requires_both_proof_paths(self):
        for root in ("Scott.Full.equation", "TLCA22.Direct.equation",
                     "TLCA22.Direct.separate", "TLCA22.directFull"):
            with self.subTest(root=root), self.assertRaises(ValueError):
                audit({k: v for k, v in self.roots.items() if k != root}, self.report)

    def test_unexpected_or_missing_axiom(self):
        for replacement in ("", "sorryAx, ", "arbitrary, "):
            with self.assertRaises(ValueError):
                audit(self.roots, self.report.replace("Classical.choice, ", replacement))

    def test_forbidden_even_if_listed(self):
        self.roots["Scott.incomplete"].append("sorryAx")
        with self.assertRaises(ValueError):
            audit(self.roots, self.report.replace("Quot.sound]", "Quot.sound, sorryAx]", 1))

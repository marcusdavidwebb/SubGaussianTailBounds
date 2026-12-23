"""Exercise the eight-target Lean gate against independent synthetic declarations."""

from pathlib import Path
import tempfile
import unittest

if __package__:
    from .test_verification import LeanFixture, gate
else:
    from test_verification import LeanFixture, gate


from scripts import replay_lean_modules as replay


class AdministrativeTargetTests(unittest.TestCase):
    def test_report_requires_all_eight_theorems(self):
        targets = ("SubGaussian.Current.general", "SubGaussian.Current.unit",
                   "SubGaussian.Optimality.unitLower", "SubGaussian.Optimality.unitUpper",
                   "SubGaussian.Optimality.generalLower", "SubGaussian.Optimality.generalUpper",
                   "SubGaussian.Manuscript.symbolic", "SubGaussian.Manuscript.main")
        report = "".join(f"AUDIT_TARGET {name}\n" for name in targets) + (
            "AUDIT_AXIOMS [propext, Classical.choice, Quot.sound]\n"
            "AUDIT_COMPLETE 8 targets; 10 visited constants\n"
            "CANONICAL_ACCEPTANCE_COMPLETE 8 targets\n")
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory)
            (source / "SingularValueBounds.lean").write_text("")
            self.assertEqual(replay.validate_report(report, source), (8, 10))
            for name in targets:
                with self.subTest(target=name):
                    with self.assertRaisesRegex(ValueError, "Missing final theorem declarations"):
                        replay.validate_report(report.replace(name, "Unrelated.theorem"), source)
            with self.assertRaisesRegex(ValueError, "exact canonical acceptance"):
                replay.validate_report(report.replace("COMPLETE 8 targets\n", "COMPLETE 2 targets\n"),
                                       source)


# Keep all four arguments and the universe relevant to definitional equality.
# Rebind the generated specification to these tiny predicates, without building
# a module named MainTheoremStatement or loading any actual project proof.
PREDICATES = """import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
namespace AcceptanceFixtures
universe u
def GeneralSingularValueTailBound (a b c d : ℝ) : Prop :=
  ∀ (_ : Type u), (a, b, c, d) = (a, b, c, d)
def UnitSingularValueTailBound := GeneralSingularValueTailBound.{u}
namespace Constants
""" + "".join(
    f"def {regime}{field} : ℝ := 1\n"
    for regime in ("general", "unit") for field in ("Alpha", "Beta", "Gamma", "Delta")
) + "end Constants\nend AcceptanceFixtures\n"

CURRENT = """import AcceptanceFixtures
namespace SubGaussian.Current
universe u
theorem general : AcceptanceFixtures.GeneralSingularValueTailBound.{u} 1 1 1 1 := fun _ => rfl
theorem unit : AcceptanceFixtures.UnitSingularValueTailBound.{u} 1 1 1 1 := fun _ => rfl
end SubGaussian.Current
"""

SYMBOLIC = """theorem symbolic : ∃ c : ℝ, 0 < c ∧
    AcceptanceFixtures.GeneralSingularValueTailBound.{u} c (Real.sqrt (2 * c)) c (Real.sqrt (c / 2)) :=
  ⟨1, by norm_num, fun _ => rfl⟩
"""
MAIN = """theorem main : ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
    AcceptanceFixtures.GeneralSingularValueTailBound.{u} a b c d :=
  ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, fun _ => rfl⟩
"""


class ManuscriptTargetTests(LeanFixture):
    def test_exact_manuscript_targets(self):
        self.compile_predicates(PREDICATES)
        imports, specification = gate.expected_source().split("namespace CanonicalAcceptanceExpected", 1)
        self.assertEqual(imports.splitlines(), [
            "import MainTheoremStatement", "import SingularValueBounds.Canonical.Constants"])
        # Only positive targets use the satisfiable predicates. Reuse the
        # obstruction controls unchanged while varying the manuscript statements.
        rebound = "".join(line if line.startswith(self.obstruction_prefixes)
                          else line.replace("SubGaussian.", "AcceptanceFixtures.")
                          for line in specification.splitlines(keepends=True))
        self.compile("CanonicalAcceptanceExpected",
                     "import AcceptanceFixtures\nnamespace CanonicalAcceptanceExpected" + rebound)
        self.compile("SingularValueBounds.Canonical.Results", CURRENT)
        self.compile_obstructions()
        auditor = self.root / "CanonicalAcceptanceAudit.lean"
        auditor.write_text(gate.external_audit_source(include_library=False))
        wrong_type = "Wrong exact canonical type: SubGaussian.Manuscript."
        cases = (
            ("valid", SYMBOLIC, MAIN, None),
            ("beta", SYMBOLIC.replace("2 * c", "3 * c"), MAIN, wrong_type + "symbolic"),
            ("delta", SYMBOLIC.replace("c / 2", "c / 3"), MAIN, wrong_type + "symbolic"),
            ("hypothesis", SYMBOLIC, MAIN.replace("main :", "main (_h : True) :"), wrong_type + "main"),
            ("universe", SYMBOLIC.replace(".{u}", ".{0}"), MAIN, "Wrong universe parameters"),
            ("weakened", SYMBOLIC, MAIN.replace("0 ≤ d", "True").replace(
                "le_rfl, fun _", "trivial, fun _"), wrong_type + "main"),
            ("kind", SYMBOLIC, MAIN.replace("theorem main", "def main"), "must be a theorem"),
            ("missing", SYMBOLIC, "", "Missing canonical target: SubGaussian.Manuscript.main"),
            ("axiom", "axiom invented : False\n" + SYMBOLIC.replace(
                "⟨1, by norm_num, fun _ => rfl⟩", "False.elim invented"), MAIN, "Forbidden axiom"),
        )
        for label, symbolic, main, expected_error in cases:
            with self.subTest(case=label):
                self.compile("SingularValueBounds.Manuscript.Results",
                             "import AcceptanceFixtures\nnamespace SubGaussian.Manuscript\nuniverse u\n"
                             + symbolic + main + "end SubGaussian.Manuscript\n")
                result = self.run_lean("--run", str(auditor), "--", "--focused")
                if expected_error is None:
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertIn("CANONICAL_ACCEPTANCE_COMPLETE 8 targets", result.stdout)
                else:
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertIn(expected_error, result.stdout)

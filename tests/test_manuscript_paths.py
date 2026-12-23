"""The compiled proof must use the named result, including across helper lemmas."""
if __package__:
    from .test_verification import LeanFixture, SOURCE
else:
    from test_verification import LeanFixture, SOURCE


class ProofPathTests(LeanFixture):
    def test_used_vs_imported(self):
        # Retain the production loader and traversal, with a two-module proof map.
        template = (SOURCE / "lean/Verification/ManuscriptPaths.lean").read_text()
        start = template.index("private def obligations")
        end = template.index("private def audit", start)
        fixture = template[:start] + """
private def obligations : List (Name × Name × Name) :=
  [(`main, `required, `Helper)]

""" + template[end:]
        auditor = self.root / "Paths.lean"
        auditor.write_text(fixture)
        self.compile("SingularValueBounds.Manuscript.Helper", """
theorem SubGaussian.Manuscript.required : True := True.intro
""")
        for proof, accepted in [("required", True), ("True.intro", False)]:
            with self.subTest(proof=proof):
                self.compile("SingularValueBounds.Manuscript.Results", f"""
import SingularValueBounds.Manuscript.Helper
namespace SubGaussian.Manuscript
private theorem bridge : True := {proof}
theorem main : True := bridge
end SubGaussian.Manuscript
""")
                result = self.run_lean("--run", str(auditor))
                if accepted:
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertIn("MANUSCRIPT_PATHS_COMPLETE 1 proof dependencies", result.stdout)
                    self.assertIn("bridge", result.stdout)
                else:
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertIn("No proof-body dependency", result.stdout)

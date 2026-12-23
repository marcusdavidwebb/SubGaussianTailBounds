"""Isolated import-closure tests, independent of the mathematical argument."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from scripts import check_manuscript_imports as gate


HELPER = "SingularValueBounds.Manuscript.Helper"
FORBIDDEN = "SingularValueBounds.KL.Legacy"


class ImportTests(unittest.TestCase):
    def setUp(self):
        self.paths = {name: Path(name + ".lean") for name in (gate.STATEMENT, HELPER, gate.RESULTS)}
        self.trusted = {gate.name_key("Init")}
        self.report = {"source": [
            {"path": str(self.paths[name]), "imports": [(gate.name_key(dep), dep)]}
            for name, dep in zip(self.paths, ("Init", gate.STATEMENT, HELPER))
        ], "compiled": []}

    def reject(self, error):
        with self.assertRaisesRegex(ValueError, error):
            gate.check(self.paths, Path("."), self.trusted, self.report)

    def test_cli_outside_checkout(self):
        text = subprocess.check_output(
            [sys.executable, "-B", gate.__file__, "--help"], cwd=gate.ROOT.parent, text=True)
        self.assertIn("--work-dir", text)

    def test_structural_name_not_display(self):
        # A single quoted component differs from a sequence of components.
        self.report["source"][1]["imports"].append((f"s{len(HELPER)}:{HELPER}", HELPER))
        self.reject("Forbidden source")

    def test_unreachable_helper(self):
        self.report["source"][-1]["imports"] = [(gate.name_key(gate.STATEMENT), gate.STATEMENT)]
        self.reject("Unreachable manuscript sources")

    def test_missing_compiled_modules(self):
        self.reject("Missing compiled modules")

    def test_project_cannot_be_trusted(self):
        self.trusted.add(gate.name_key(HELPER))
        self.reject("project module in trusted inventory")


@unittest.skipUnless(os.environ.get("SVB_LEAN_TEST_WORK_DIR"),
                     "Set SVB_LEAN_TEST_WORK_DIR to the existing external workspace.")
class LeanImportTests(unittest.TestCase):
    def test_indirect_import_in_source_and_artifact(self):
        # This tiny DAG uses only Init. No checkout or project artifacts are on
        # its search path, and no substitute for the statement is compiled.
        work = Path(os.environ["SVB_LEAN_TEST_WORK_DIR"]).resolve()
        if work.is_relative_to(gate.ROOT):
            self.fail("Expected an external Lean workspace")
        elan = os.environ.get("SVB_ELAN_BIN", str(Path.home() / ".elan/bin/elan"))
        toolchain = (gate.ROOT / "lean-toolchain").read_text().strip()
        installed = subprocess.check_output([elan, "toolchain", "list"], text=True)
        self.assertIn(toolchain, {line.split()[0] for line in installed.splitlines() if line.split()})
        with tempfile.TemporaryDirectory(prefix="import-test-", dir=work) as temporary:
            root = Path(temporary).resolve()

            def lean(*args):
                return subprocess.check_output(
                    [elan, "run", toolchain, "lean", *args], text=True, cwd=root,
                    env=dict(os.environ, LEAN_PATH=str(root)), timeout=300)

            def compile_module(name, source):
                path = root.joinpath(*name.split(".")).with_suffix(".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(source)
                lean("-o", path.with_suffix(".olean"), path)
                return path

            def inspect():
                return json.loads(lean("--run", gate.ROOT / "lean/Verification/ManuscriptImports.lean",
                                       "--", *paths.values()))

            helper = compile_module(HELPER, "import Init\n")
            results = compile_module(gate.RESULTS, f"import {HELPER}\n")
            paths = {gate.RESULTS: results, HELPER: helper}
            report = inspect()
            trusted = {item["key"] for item in report["compiled"]
                       if item["name"].split(".")[0] == "Init"}
            gate.check(paths, root, trusted, report)
            compile_module(FORBIDDEN, "import Init\n")
            compile_module(HELPER, f"import {FORBIDDEN}\n")
            with self.assertRaisesRegex(ValueError, "Forbidden source .*" + FORBIDDEN):
                gate.check(paths, root, trusted, inspect())
            helper.write_text("import Init\n")
            with self.assertRaisesRegex(ValueError, "Forbidden compiled module: " + FORBIDDEN):
                gate.check(paths, root, trusted, inspect())

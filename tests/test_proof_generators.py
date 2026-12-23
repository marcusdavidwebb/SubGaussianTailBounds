"""Fast checks of proof proposals and file synchronization. Lean verifies the bounds."""
import json
import sys
import tempfile
import unittest
from decimal import localcontext
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "lean/SingularValueBounds"
with patch.object(sys, "path", [str(ROOT / "scripts"), *sys.path]):
    import generate_general_lower as lower
    import generate_general_upper as upper
    import generate_general_upper_moments as moments
    import generate_lower_support as support
    import generate_unit_lower as unit


class ProofGeneratorTests(unittest.TestCase):
    def test_small_witness_tables_match_committed_bytes(self):
        m, g, rows = json.loads(upper.DATA.read_text())["profiles"][0]
        with localcontext() as ctx:
            ctx.prec = 48
            profile = upper.profile(m, g, rows)
            evidence = support.evidence(support.generate_rows(), 0)
        self.assertEqual(profile.encode(), (PROOFS / f"GeneralUpper/Profile{m}.lean").read_bytes())
        self.assertEqual(evidence.encode(), (PROOFS / "LowerSupport/Evidence000.lean").read_bytes())

    def test_rounding_and_moment_branches(self):
        q = Fraction(1, 3)
        self.assertEqual((unit.scaled(unit.down(q)), unit.scaled(unit.up(q))),
                         (333333333, 333333334))
        with self.assertRaises(ValueError):
            unit.scaled(q)
        self.assertEqual(moments.scalar_bound(3), 25)
        self.assertGreater(moments.scalar_bound(4), 5**3)

    def test_lower_cell_indices(self):
        band = lower.exp_band(0, 250000000)
        rows = [[(0, 50000000, 14200000000, 0, 0, 0, 20285529299)]]
        bounds = [16, 14743443448, 21736853494, 26141966890]
        text = lower.cell(band, rows, 0, 0, bounds + [0])
        self.assertIn("⟨0, 14841336821, [⟨1484134, 2473922⟩, ⟨1486634, 2484133⟩]⟩", text)
        for bad in (-1, 1):
            with self.subTest(index=bad), self.assertRaisesRegex(ValueError, "support index"):
                lower.cell(band, rows, 0, 0, bounds + [bad])

    def test_reject_malformed_rows(self):
        with tempfile.TemporaryDirectory() as name, patch.object(lower, "HERE", Path(name)):
            source = Path(name) / "general_lower.txt"
            for row in ("row 0 1", "row 1", "row 0\n2 3 4"):
                source.write_text(f"band 0 1800000 100000\nline 1 2\n{row}\n")
                with self.subTest(row=row), self.assertRaises(ValueError):
                    list(lower.parse())

    def test_check_rejects_stale_or_extra_output_without_writing(self):
        with tempfile.TemporaryDirectory() as name, patch.object(lower, "OUTPUT", Path(name)), \
                patch.object(lower, "sources", return_value=[("Band00", "fixture\n")]), \
                patch.object(sys, "argv", ["generate_general_lower.py", "--check"]):
            path = Path(name) / "Band00.lean"
            with self.assertRaisesRegex(SystemExit, "Band00.lean"):
                lower.main()
            self.assertFalse(path.exists())
            path.write_bytes(b"stale\n")
            with self.assertRaisesRegex(SystemExit, "Band00.lean"):
                lower.main()
            self.assertEqual(path.read_bytes(), b"stale\n")
            path.write_bytes(b"fixture\n")
            extra = path.parent / "nested/Obsolete.lean"
            extra.parent.mkdir()
            extra.touch()
            with self.assertRaisesRegex(SystemExit, "Obsolete.lean"):
                lower.main()
            self.assertTrue(extra.exists())

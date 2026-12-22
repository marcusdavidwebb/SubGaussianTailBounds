"""Generate the lower determinant supports and their Lean witnesses.

Input columns use a common denominator 10^10. They are, in order,
the lower and upper cubic means, the exponential test parameter, variance
penalty, weight parameter, bonus, common height, two slopes and two heights.
The unweighted tests have weight parameter zero. The small rounding
allowance at the common height is checked in the profile application.
"""

import argparse
from decimal import Decimal, localcontext
from functools import lru_cache
from math import ceil, floor
from pathlib import Path

from general_upper_curves import F, _Polynomial, _split, _log_witness, _record, PRECISION

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(__file__).with_name("lower_support.txt")
UNIT = 10**10
GRID = UNIT * 4096
EXTRA = 100000


@lru_cache(maxsize=None)
def cuts(m0, m1):
    """Keep x³ ≤ m₁ and exclude an open interval where the rest of the
    normalized coordinates cannot bring the sum of cubes up to m₀.
    """
    scale = 10**7
    left, right = 0, scale
    while left + 1 < right:
        mid = (left + right) // 2
        if mid**3 < m1 * scale**3:
            left = mid
        else:
            right = mid
    end = F(right, scale)

    def excluded(i):
        x = F(i, scale)
        return x**3 < m0 and (1 - x*x)**3 < (m0 - x**3)**2

    # The minimum of x³ + (1-x²)^(3/2) is at 1/sqrt(2).
    center = 7071068
    if not excluded(center):
        return [(F(0), end)]

    def boundary(inside, outside):
        while abs(inside - outside) > 1:
            mid = (inside + outside) // 2
            if excluded(mid):
                inside = mid
            else:
                outside = mid
        return F(inside, scale)

    return [(F(0), boundary(center, 0)), (boundary(center, scale), end)]


def segments(params, lo, hi):
    """Bound the derivative by comparison of Bernstein coefficients.

    Use its sign if possible. Near a critical point a negative lower
    bound can also suffice, after checking the endpoint value.
    """
    s, u, v, w, ev, h, c = params
    X = _Polynomial([0, 1])
    T = _Polynomial([0, s, u, v, -w])
    E = _Polynomial([2*s, ev, -4*s])
    D = 1 - X*E
    D1 = D.derivative()
    degree = 8
    num = T.derivative()*D + D1*F(1, 2)
    den = D
    if c:
        degree = 25
        num = ((num*D - h*X*(2*D - X*D1))*D*E*E*E
               - 2*c*X*((D - X*D1)*(E*E + 2)*E - 2*X*D*E.derivative()))
        den = D*D*D*E*E*E

    # Use the same common denominator for the numerator and denominator
    # of the derivative so ratios survive every dyadic subdivision.
    numerator, sn = num.bernstein(degree, lo, hi)
    denominator, sd = den.bernstein(degree, lo, hi)
    numerator = [x*sd for x in numerator]
    denominator = [x*sn for x in denominator]
    dgap = (GRID*D - 1).bernstein(4, lo, hi)[0]
    egap = (GRID*E - 1).bernstein(3, lo, hi)[0] if c else [1]
    steps = []

    def try_step(a, b, up, slope):
        x = F(a if up else b, GRID)
        gap, coeff = D.at(x), E.at(x)
        log_gap = _log_witness(gap)
        value = T.at(x) + F(log_gap, 2*PRECISION) - h*x*x/gap
        if c:
            value -= c*x*x*(1 + 2/(coeff*coeff))/(gap*gap)
        change = F(slope*((b-a) if up else (a-b)), GRID**2)
        if value < 0 or value + change < 0:
            return False
        steps.append(_record(b, slope, str(up).lower(), log_gap))
        return True

    def visit(a, b, num, den, gap, coeff):
        if min(gap) >= 0 and min(coeff) >= 0 and min(den) > 0:
            if min(num) >= 0 and try_step(a, b, True, 0):
                return
            if max(num) <= 0 and try_step(a, b, False, 0):
                return
            slope = min(x*GRID // z for x, z in zip(num, den))
            if try_step(a, b, True, slope):
                return
        if (a + b) % 2 or a == b:
            raise ValueError(f"uncertified interval [{a}/{GRID}, {b}/{GRID}] for {params}")
        pairs = [_split(s) for s in (num, den, gap, coeff)]
        mid = (a + b) // 2
        visit(a, mid, *(pair[0] for pair in pairs))
        visit(mid, b, *(pair[1] for pair in pairs))

    visit(int(lo*GRID), int(hi*GRID), numerator, denominator, dgap, egap)
    return "[" + ", ".join(steps) + "]"


def endpoint(row, index):
    """Round the prior terms upward and the polynomial minorant downward."""
    m0, m1, s, w, d, nu, _, b0, b1, A0, A1 = (F(v, UNIT) for v in row)
    m, slope, height = (m0, b0, A0) if index == 0 else (m1, b1, A1)

    def up(x):
        return F(ceil(x*UNIT), UNIT)

    h = up(1/(2*d)) if d else 0
    c = up(5/(28*d*d)) if d else 0
    ld = F(int((Decimal(d.numerator)/Decimal(d.denominator)).ln()*UNIT)+1, UNIT) if d else 0
    cost = ld - 1 + F(35, 100) if d else 0
    u = F(floor((height + w*m*m - slope*m - cost)*UNIT) + EXTRA, UNIT)
    params = (s, u, slope, w, 2*s*(m + nu), h, c)
    if any((x*GRID).denominator != 1 for x in params):
        raise ValueError(f"coefficient off the fixed grid for {row}")
    vals = _record(*(int(x*GRID) for x in params))
    spans = cuts(m0, m1)
    lo, hi = spans[0]
    left = segments(params, lo, hi)
    right = "none"
    if len(spans) == 2:
        z, end = spans[1]
        right = "some " + _record(int(z*GRID), int(end*GRID), segments(params, z, end))
    return _record(int(height*UNIT) + EXTRA, int(ld*UNIT), vals, int(hi*GRID), left, right)


def support(row):
    return _record(*row[:6], row[6]+EXTRA)


def data(rows):
    lines = ["""import SingularValueBounds.LowerSupport.Statement

/-! Generated by scripts/generate_lower_support.py. -/
namespace SingularValueBounds.LowerSupport
"""]
    for i, group in enumerate(rows):
        lines.append(f"def support{i:03d} : List Support := [\n  " +
                     ",\n  ".join(support(r) for r in group)+"]\n")
    lines.append("def table : List (List Support) := [\n  " +
                 ",\n  ".join(", ".join(f"support{i:03d}" for i in range(k, k+10))
                               for k in range(0, 200, 10)) + "]\n")
    lines.append("def lookup (j : ℕ) : List Support := table[j]?.getD []\n")
    lines.append("end SingularValueBounds.LowerSupport\n")
    return "\n".join(lines)


def generate_rows():
    groups = [[] for _ in range(200)]
    for line in SOURCE.read_text(encoding="utf-8").splitlines():
        row = tuple(map(int, line.split()))
        i, rem = divmod(row[0], UNIT//200)
        if len(row) != 11 or not 0 <= i < 200 or rem or row[1] != (i+1)*UNIT//200:
            raise ValueError("invalid supporting line")
        groups[i].append(row)
    if not all(groups):
        raise ValueError("missing cubic-mean interval")
    return groups


def evidence(rows, first):
    lines = ["""import SingularValueBounds.LowerSupport.Check
import SingularValueBounds.LowerSupport.Data

/-! Generated by scripts/generate_lower_support.py. -/
namespace SingularValueBounds.LowerSupport
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000
"""]
    for i in range(first, first + 10):
        names = []
        for j, row in enumerate(rows[i]):
            name = f"pair{i:03d}_{j}"
            names.append(name)
            lines.append(f"private def {name} : Witness :=\n  " +
                         _record(endpoint(row, 0), endpoint(row, 1)) + "\n")
        lines.append(f"theorem checked{i:03d} : verify support{i:03d} ["+
                     ", ".join(names)+"] = true := by\n  decide +kernel\n")
    lines.append("end SingularValueBounds.LowerSupport\n")
    return "\n".join(lines)


def assembly():
    lines = ["import SingularValueBounds.LowerSupport.Sound"]
    lines.extend(f"import SingularValueBounds.LowerSupport.Evidence{i:03d}"
                 for i in range(0, 200, 10))
    lines.append("""
/-! Generated by scripts/generate_lower_support.py. -/
namespace SingularValueBounds.LowerSupport
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
""")
    for i in range(200):
        lines.append(f"theorem valid{i:03d} : ∀ r ∈ support{i:03d}, r.Valid := verify_sound checked{i:03d}")
    lines.append("""
private lemma prepend {rs : List Support} {xs : List (List Support)}
    (h : ∀ r ∈ rs, r.Valid) (ht : ∀ s ∈ xs, ∀ r ∈ s, r.Valid) :
    ∀ s ∈ rs::xs, ∀ r ∈ s, r.Valid := List.forall_mem_cons.mpr ⟨h,ht⟩

private theorem table_valid : ∀ s ∈ table, ∀ r ∈ s, r.Valid :=
""".rstrip())
    for j in range(0, 200, 5):
        lines.append("  "+" ".join(f"prepend valid{i:03d} <|" for i in range(j, j+5)))
    lines.append("""  by simp

theorem lookup_valid (j : ℕ) : ∀ r ∈ lookup j, r.Valid := by
  unfold lookup
  cases h : table[j]? with
  | none => simp
  | some xs => exact table_valid xs (List.mem_of_getElem? h)

end SingularValueBounds.LowerSupport
""")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    rows = generate_rows()
    files = {"Data.lean": data(rows), "All.lean": assembly()}
    with localcontext() as ctx:
        ctx.prec = 48
        for i in range(0, 200, 10):
            files[f"Evidence{i:03d}.lean"] = evidence(rows, i)
    out = ROOT / "lean" / "SingularValueBounds" / "LowerSupport"
    if args.check:
        changed = [name for name, text in files.items()
                   if not (out / name).exists() or (out / name).read_bytes() != text.encode("utf-8")]
        obsolete = [p.name for p in out.glob("Evidence*.lean") if p.name not in files]
        if changed or obsolete:
            raise SystemExit("Outdated lower support tables: " + ", ".join(changed+obsolete))
        print(f"Checked {sum(map(len, rows))} determinant supports")
    else:
        out.mkdir(parents=True, exist_ok=True)
        for name, text in files.items():
            (out / name).write_bytes(text.encode("utf-8"))


if __name__ == "__main__":
    main()

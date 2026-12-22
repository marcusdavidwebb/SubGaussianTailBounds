#!/usr/bin/env python3
"""Generate the rational witnesses for the unit lower comparison.

Each vertical or horizontal split partitions one closed parameter range.
The displacement bounds within each leaf are consecutive, with the left
endpoint supplied by the previous interval.  Lean checks the resulting tree
and all inequalities, including the log and square root bounds.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, factorial, isqrt
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "lean/SingularValueBounds/UnitLower"
SCALE = 10**9
ALPHA, RATE, SLOPE = map(Q, (".42", ".3986", ".6314"))
CAP, BASE, SMALL = map(Q, ("1.41422", ".70711", ".315"))
FLOORS = [Q(j, 40) for j in (35, 33, 37, 34, 36, 32, 38, 30, 28, 40, 24, 20, 16, 12, 0)]
BANDS = [
    "0 .30 1.1 1.04",
    ".30 .65 .7 1.10",
    ".65 .80 .60 1.20",
    ".80 1.25 .6 1.30",
]
Box = tuple[Q, Q, Q, Q]
Band = tuple[Q, Q, Q, Q]
DOMAIN = tuple(map(Q, (".001666666", ".45", ".063", "1")))


def scaled(q: Q) -> int:
    n = q * SCALE
    if n.denominator != 1 or n < 0:
        raise ValueError(f"Not a nonnegative decimal witness: {q}")
    return n.numerator


def down(x: Q) -> Q:
    return Q(int(x * SCALE), SCALE)


def up(x: Q) -> Q:
    return Q(ceil(x * SCALE), SCALE)


def root(x: Q) -> Q:
    return Q(isqrt(int(x * SCALE**2)), SCALE)


@lru_cache(maxsize=None)
def log_bound(x: Q) -> Q:
    """Use the same eight-term Horner polynomial as the Lean checker."""
    if x < 1:
        raise ArithmeticError(x)
    if x == 1:
        return Q(0)
    with localcontext() as ctx:
        ctx.prec = 30
        proposal = Q((Decimal(x.numerator) / Decimal(x.denominator)).ln())
    y = up(proposal)
    margin = Q(1, SCALE)
    while True:
        s = y / 16
        t = sum(s**i / factorial(i) for i in range(9))
        if x <= t**16:
            return y
        y += margin
        margin *= 2


def steps(box: Box, z: Q, stop: Q):
    a, b, _, T = box
    # A limited number of improvements only affects the size of the
    # resulting tree. A shortfall is covered by the transform or a split.
    for _ in range(9):
        t = a * (ALPHA + z)
        beta = T / (1 + a * (ALPHA + T * z))
        L = 2 * (1 + t) - beta * (2 * t + t * t + a * a)
        r = up(2 / (L + root(L * L - 4 * (1 - a * a))))
        if r >= 1:
            return
        if beta > r or 1 + r*r > r * (L + a*a*r):
            raise ArithmeticError("Invalid ratio", r, box)
        base = 1 - r*r
        if b <= Q(1, 8) and r*r >= Q(".81") and 5*b*b <= base:
            base += Q(".4") * a*a
        end = min(stop, down(base / SLOPE))
        if end <= z:
            return
        yield end, r
        z = end
        if z >= stop:
            return


@lru_cache(maxsize=None)
def gain(b: Q, floor: Q):
    if floor <= 2*b:
        return Q(0), Q(0), Q(0)
    h = root(floor**2 + 4*b*b*(1+floor**2))
    ratio = floor * (h + floor*(1+2*b*b)) / (2*b*(h+b*(2+floor**2)))
    ell = log_bound(ratio)
    J = (floor-2*b)/(1+b*floor) - 4*b*b/h*ell
    return h, ell, down(J) if J >= 0 else None


@lru_cache(maxsize=None)
def area(a: Q, b: Q, T: Q, floor: Q):
    """Integrate each active line up to the point of tangency."""
    r = 2 / (a+b)
    x, y = Q("1.1")*T, 12*T
    lines = [("cap", CAP, Q(0)), ("short", BASE, x), ("long", SMALL, y)]
    cuts = [CAP, r, x/(CAP-BASE), (y-x)/(BASE-SMALL)]
    if floor > BASE:
        cuts.append(x/(floor-BASE))
    if floor > SMALL:
        cuts.append(y/(floor-SMALL))
    cuts = sorted({max(CAP, min(r, u)) for u in cuts})
    segments = []
    for u, v in zip(cuts, cuts[1:]):
        line, c, d = min(lines, key=lambda t: t[1] + 2*t[2]/(u+v))
        flat = c + d/u <= floor
        if not flat and c + d/v < floor:
            raise ArithmeticError("Straddling a floor", floor, u, v)
        key = (line, flat)
        if segments and segments[-1][0] == key:
            u = segments.pop()[1]
        segments.append((key, u, v, c, d))
    pieces = []
    total = (CAP*CAP-1)/2
    for (line, flat), u, v, c, d in segments:
        ell = Q(0) if flat else log_bound(v/u)
        total += floor*(v-u) if flat else c*(v-u)+d*ell
        pieces.append((v, line, flat, ell))
    k = max(floor, min(c+d/r for _, c, d in lines))
    slope = total-r*k-(1+ALPHA**2)/2
    bound = up(max(Q(0), k-ALPHA + max(a*slope, b*slope)))
    return bound, pieces


def transform(box: Box, band: Band, z: Q, Z: Q, cost: Q, J: Q) -> bool:
    a, b, t, T = box
    _, _, gamma, v = band
    A = 1 + ALPHA*a
    y = t*a*z/A
    Y = T*b*Z/(1+ALPHA*b)
    beta = t/(1+b*(ALPHA+t*Z))
    H = b*b*(1+2*log_bound(1/b))
    p = gamma*(v+gamma*Y/4-beta*beta*max(0, v-2*H))
    U = beta**2 * J / (1+gamma*Y/2)**2
    q = RATE/gamma
    if not (p >= 0 and q*p <= 1 and p+q <= 2):
        return False
    rhs = z*A*(2-p-q+y*(1-q*p))+A**2*U*(1+q*y)
    return 2*cost*(1+p*Y-U*a*t) <= rhs


def partition(box: Box, band: Band, z: Q, Z: Q, cost: Q, J: Q, depth: int = 0):
    if transform(box, band, z, Z, cost, J):
        return [Z]
    if depth >= 10:
        return None
    mid = down((z+Z)/2)
    left = partition(box, band, z, mid, cost, J, depth+1)
    if left is None:
        return None
    right = partition(box, band, mid, Z, cost, J, depth+1)
    return None if right is None else left + right


def lean_box(values) -> str:
    return "⟨" + ", ".join(f"point {scaled(x)}" for x in values) + "⟩"


def leaf_text(intervals, data):
    head = ".leaf [" + ", ".join(
        f"⟨{scaled(end)}, {scaled(r)}⟩" for end, r in intervals
    ) + "]"
    if data is None:
        return head+" none"
    floor, cost, entropy, root_data, pieces, ends = data
    steps_text = ", ".join(
        f"⟨fraction {v.numerator} {v.denominator}, .{line}, "
        f"{str(flat).lower()}, point {scaled(ell)}⟩"
        for v, line, flat, ell in pieces
    )
    bounds = (f"⟨point {scaled(floor)}, point {scaled(cost)}, point {scaled(entropy)}, "
              f"{lean_box(root_data)}, [{steps_text}]⟩")
    return head+f" (some ⟨{bounds}, [{', '.join(str(scaled(e)) for e in ends)}]⟩)"


def solve_leaf(box: Box, band: Band):
    a, b, _, T = box
    z0, Z, _, _ = band
    advances = list(steps(box, z0, Z))
    z = advances[-1][0] if advances else z0
    if z >= Z:
        return leaf_text(advances, None)
    for L in FLOORS:
        root_data = gain(b, L)
        J = root_data[2]
        if J is None:
            continue
        C, pieces = area(a, b, T, L)
        if not transform(box, band, z, z, C, J):
            continue
        ends = partition(box, band, z, Z, C, J)
        if ends is None:
            continue
        # Remove late determinant steps whenever the same transform works.
        while advances:
            earlier = advances[-2][0] if len(advances) > 1 else z0
            if not transform(box, band, earlier, ends[0], C, J):
                break
            advances.pop()
        return leaf_text(advances, (L, C, log_bound(1/b), root_data, pieces, ends))
    return None


@dataclass
class Node:
    box: Box
    leaves: int
    text: str
    children: tuple[Node, ...] = ()


def build(box: Box, band: Band) -> Node:
    leaf = solve_leaf(box, band)
    if leaf is not None:
        return Node(box, 1, leaf)
    a, b, t, T = box
    if 3*(b-a) >= T-t:
        x = down((a+b)/2)
        first, second = (a,x,t,T), (x,b,t,T)
        axis = "vertical"
    else:
        x = down((t+T)/2)
        first, second = (a,b,t,x), (a,b,x,T)
        axis = "horizontal"
    if first == box or second == box:
        raise ArithmeticError("Uncovered box", box, band)
    left = build(first, band)
    right = build(second, band)
    return Node(box, left.leaves+right.leaves, f"{axis} {scaled(x)}", (left,right))


def tree_text(node: Node, indent: int = 2) -> str:
    if not node.children:
        return " "*indent + "(" + node.text + ")"
    return (" "*indent + "(." + node.text + "\n" +
            "\n".join(tree_text(c, indent+2) for c in node.children) + ")")


def chunks(node: Node, size: int):
    if node.leaves <= size:
        yield node
    else:
        for child in node.children:
            yield from chunks(child, size)


def proof(node: Node, names: dict[int, str]) -> str:
    if id(node) in names:
        return names[id(node)]
    axis, value = node.text.split()
    left, right = (proof(c, names) for c in node.children)
    return f"({axis} (B := {lean_box(node.box)}) (d := point {value}) (by decide +kernel)\n    {left}\n    {right})"


def chunk_text(node: Node, band: Band, name: str) -> str:
    return f"""
private def {name}Data : Tree :=
{tree_text(node)}

theorem {name} : Covered {lean_box(band)} {lean_box(node.box)} :=
  tree_sound {name}Data (by decide +kernel) (by decide +kernel)
"""


HEADER = """import SingularValueBounds.UnitLower.Cover

/-! Generated by scripts/generate_unit_lower.py. All bounds and partitions
are checked in Lean. -/

namespace SubGaussian.UnitLower.Check
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
"""
END = "\nend SubGaussian.UnitLower.Check\n"

def render() -> dict[Path, str]:
    # Split the data into independent compilation and kernel replay jobs.
    # Short local proofs combine each group of at most 32 leaves.
    groups: list[str] = []
    table = []
    items = {}
    for i, params in enumerate(BANDS, 1):
        band = tuple(map(Q, params.split()))
        tree = build(DOMAIN, band)
        names = {}
        for j, node in enumerate(chunks(tree, 32)):
            name = f"part{i}_{j}"
            names[id(node)] = name
            groups.append(chunk_text(node, band, name))
        table.append(f"""
theorem covered{i} : Covered {lean_box(band)} {lean_box(DOMAIN)} :=
  {proof(tree, names)}
""")
        print(f"Band {i}: {tree.leaves} leaves, {len(names)} groups")
    imports = []
    for k in range(0, len(groups), 8):
        name = f"Group{k//8:02d}"
        imports.append(f"import SingularValueBounds.UnitLower.MidTables.{name}")
        items[Path("MidTables") / (name + ".lean")] = HEADER + "".join(groups[k:k+8]) + END
    head = HEADER.replace("import SingularValueBounds.UnitLower.Cover", "\n".join(imports))
    items[Path("MiddleTable.lean")] = head + "".join(table) + END
    return items


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail on missing or stale output")
    args = parser.parse_args()
    items = render()
    old = {f.relative_to(OUTPUT) for f in (OUTPUT / "MidTables").glob("Group*.lean")}
    bad = False
    for path, text in items.items():
        target = OUTPUT / path
        data = text.encode("utf-8")
        if args.check:
            if not target.exists() or target.read_bytes() != data:
                print(f"Stale or missing: {path}")
                bad = True
        else:
            target.parent.mkdir(exist_ok=True, parents=True)
            target.write_bytes(data)
    for path in sorted(old - items.keys()):
        print(f"Obsolete generated file: {path}")
        bad = True
    return int(bad)


if __name__ == "__main__":
    raise SystemExit(main())

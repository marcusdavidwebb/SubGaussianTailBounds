"""Generate checked spectral profiles for the general upper tail.

The profile keys in general_upper.json are mass and coefficient in thousandths.
Each rectangle gives the cubic endpoints, radius, exponent, log-parameter
endpoints (zero denotes an unbounded interval), prior and Holder bounds and
tail correction. The remaining fields give the supporting lines and the
moment order. All entries except the order are in ten-thousandths. Large
coordinate entries use thousandths for the endpoints, radius and cap, then
tenths for the slope and hundredths for each pair of support values.

Arithmetic here selects rational witnesses. Lean checks all endpoint
inequalities, interpolation, coverage and applications to the row.
"""
import argparse
import json
from decimal import Decimal, localcontext
from math import factorial
from pathlib import Path

from general_upper_curves import F, evidence

ROOT = Path(__file__).resolve().parents[1]
DATA = Path(__file__).with_name("general_upper.json")


def envelopes(mass, row):
    """Yield the pointwise spectral estimates for one profile rectangle."""
    a, b, r, s, _, _, _, _, _, *params = [F(v, 10000) for v in row[:-1]]
    order = row[-1]
    J, hJ, d0, d1 = params[-4:]
    prior = params[:-4]

    def curve(m, rate, value, slope, z, alpha=0, j=1, h=0, y=0, k=0):
        gap = (2*rate, 2*(rate*m+alpha), -4*rate)
        for lo, hi, phi in [(0, F(1, 4), (0, 8, -16)), (F(1, 4), r, (1, 0, 0))]:
            poly = (0, j*rate, value-slope*m+z*(phi[0]-mass),
                    slope+z*phi[1], z*phi[2])
            yield evidence(lo, hi, poly, gap, F(j, 2), h, y/2 if y else 0, k, bool(y))

    for m, z in [(a, d0), (b, d1)]:
        yield from curve(m, s*order/(order-1), J, hJ, z)
    if len(prior) == 5:
        alpha, B, h, z0, z1 = prior
        for m, z in [(a, z0), (b, z1)]:
            yield from curve(m, s, B, h, z, alpha=alpha)
    else:
        lam, d, R0, R1, hR, eR, y, B0, h0, f0, f1, B1, h1, g0, g1 = prior
        yield from curve(a, s, R1-hR*(b-a), hR, eR, j=0, y=F(1), k=2*lam)
        for m, z0, z1 in [(a, f0, g0), (b, f1, g1)]:
            yield from curve(m, s, B0, h0, z0, h=1/d)
            yield from curve(m, s, B1, h1, z1, h=1/d, y=y, k=2*lam)


def literal(q):
    q = F(q)
    return f"⟨{q.numerator}, {q.denominator}⟩"


def record(*args):
    return "⟨" + ", ".join(s if isinstance(s, str) else literal(s) for s in args) + "⟩"


def rounded(x, up):
    # Decimal witnesses are rounded out by an additional guard amount.
    value = F(x)
    scaled = value * 10**15
    n = (scaled.numerator // scaled.denominator) + (11 if up else -10)
    return F(n, 10**15)


def decimal(q):
    q = F(q)
    return Decimal(q.numerator) / Decimal(q.denominator)


def log_lower(x):
    return rounded(decimal(x).ln(), False)


def log_upper(x):
    return rounded(decimal(x).ln(), True)


def tangent(A, B, Z):
    """Choose a positive test point just beyond the minimum of the supporting line."""
    B = rounded(decimal(B).exp(), True)
    delta = 1 - rounded(decimal(Z).exp(), True)
    left, right = 100000, 12000000
    while left < right:
        mid = (left+right)//2
        t = Decimal(mid)/1000000
        z = t.exp()
        if 1 + decimal(delta)*(z-1 + decimal(A)*((t-1)*z+1)/t**2) > decimal(B):
            right = mid
        else:
            left = mid+1
    t = F(left+1, 1000000)
    z = decimal(t).exp()
    lo, hi = rounded(z, False) - F(1, 10**9), rounded(z, True) + F(1, 10**9)
    for y in [lo, hi]:
        if not (B <= 1+delta*(y-1+A*((t-1)*y+1)/t**2)
                and 0 <= A+delta*((1-t)*y-1+A*((2-t)*y-2-t)/t)):
            raise ValueError(f"invalid supporting line {A}, {B}, {Z}")
    return record(t, delta, B, lo, hi)


def rectangle(m, g, row):
    a, b, r, s, L0, L1, P, H, nu, *params = [F(v, 10000) for v in row[:-1]]
    order = row[-1]
    J, hJ, d0, d1 = params[-4:]
    prior = params[:-4]
    curves = iter(envelopes(m, row))

    def piece():
        return record(next(curves), next(curves))

    band = record(J, hJ, d0, d1, piece(), piece())
    if len(prior) == 5:
        alpha, B, h, z0, z1 = prior
        w = record(B, h, z0, z1, piece(), piece())
        test = f".simple {literal(alpha)} {literal(log_lower(alpha))} {w}"
    else:
        lam, d, R0, R1, hR, eR, y, B0, h0, f0, f1, B1, h1, g0, g1 = prior
        residual = piece()
        firstA, firstB, lastA, lastB = piece(), piece(), piece(), piece()
        band0 = record(B0, h0, f0, f1, firstA, lastA)
        band1 = record(B1, h1, g0, g1, firstB, lastB)
        lo = decimal(R0-1).exp()
        w = record(lam, d, R0, R1, hR, eR, y, band0, band1, residual, log_upper(d),
                   rounded(lo, False), rounded(lo, True), rounded(decimal(R1-1).exp(), True))
        test = ".weighted " + w
    log_factorial = log_upper(factorial(order))
    # Reduce the effect of scaling in the Padé test at larger factorials.
    log_factorial += F(1, 10**12) * max(1, order-4)**5
    logs = record(log_lower(1-r*r), log_lower(1-nu*b), log_factorial, log_lower(F(1,2)))

    def point(L):
        c = 2+(s*g-2)*L
        return tangent(s*(g*L+nu), H-c, P-c)

    return record(a,b,r,s,L0,L1,P,H,nu,str(order),str(m == 1).lower(),test,band,
                  logs,point(L0),"some "+point(L1) if L1 else "none")


def profile(M, G, rows):
    m, g = F(M, 1000), F(G, 1000)
    top = F(71, 100) if M >= 950 else 1
    header = """import SingularValueBounds.GeneralUpper.MeanCover

/-! Generated by scripts/generate_general_upper.py. -/
namespace SingularValueBounds.KL.GeneralUpper
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

"""
    definitions = []
    strips = []
    cells = []
    for i, row in enumerate(rows):
        name = f"cell{M}_{i}"
        definitions.append(f"private def {name} : Rectangle :=\n  "+rectangle(m,g,row)+"\n\n")
        cells.append(name)
        if not row[5]:
            strips.append(record(F(row[1],10000), "[\n    "+",\n    ".join(cells)+"]"))
            cells = []
    if cells:
        raise ValueError("missing unbounded log interval")
    return header+"".join(definitions)+f"private def profile{M} : List Strip := [\n  " + ",\n  ".join(strips)+f"""]

theorem checked{M} : checkProfile {literal(m)} {literal(g)} {literal(top)} profile{M} = true := by
  decide +kernel

end SingularValueBounds.KL.GeneralUpper
"""


def large_piece(lo,hi,r,s,alpha,H,a,b,d,w0,w1):
    certificates = []
    for m, W in [(a,w0), (b,w1)]:
        coeff = (2*s, 2*(s*m+alpha), -4*s)
        certificates.append(evidence(0,r,[0,s,W,-d,0],coeff,F(1,2)))
        certificates.append(evidence(lo,hi,[H-W+d*m,s,W,-d,0],coeff,F(1,2)))
    return record(a,b,d,w0,w1,*certificates)


def large_range(row):
    k,l,r,M,ds,dt = row
    k,l,r,M = [F(x,1000) for x in (k,l,r,M)]
    rate, joint = F(100,103), F(4,25)
    if k == F(".95"):
        tail,bound = F(".47"), F(".1")
        srows = trows = [(M,(0,400,400))]
    else:
        tail,bound = F(".5"), F(".74") if l <= F(".8") else F(".69")
        srows = [(F(".60"),(24,144,319))]
        if k == F(".71"):
            srows.append((F(".66"),(63,513,564)))
        srows.append((M,ds))
        trows = [(F(".58"),(22,138,304)),(M,dt)]

    def table(s,alpha,H,rows):
        a = F(0)
        out = []
        for b, (d,w0,w1) in rows:
            out.append(large_piece(k,l,r,s,alpha,H,a,b,F(d,10),F(w0,100),F(w1,100)))
            a = b
        return "[\n      "+",\n      ".join(out)+"]"

    logs = record(log_lower(1-2*tail*l*l), 0,
                  log_upper(factorial(10))+F(1,10**8), log_lower(tail))
    return record(k,l,r,M,tail,bound,logs,
                  table(rate,joint,1,srows),table(rate*10/9,0,bound,trows))


def large(rows):
    rows = [*rows,(950,1000,313,1000,None,None)]
    header = """import SingularValueBounds.GeneralUpper.MeanLarge

/-! Generated by scripts/generate_general_upper.py. -/
namespace SingularValueBounds.KL.GeneralUpper.Large
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

"""
    parts = [header]
    names = []
    for i,row in enumerate(rows):
        name = f"range{i}"
        parts.append(f"private def {name} : Range :=\n  "+large_range(row)+"\n\n")
        names.append(name)
    parts.append("def ranges : List Range := ["+", ".join(names)+"]\n\n")
    parts.append("""theorem ranges_checked : ranges.all Range.check = true := by decide +kernel

theorem ranges_cover : intervalsCover Range.lo Range.hi 1 ⟨71,100⟩ ranges = true := by
  decide +kernel

""")
    parts.append("def point : Tangent := "+tangent(2,F("0.955"),F("-0.167"))+"\n\n")
    parts.append("""theorem point_checked : checkPass (Fr.nat 2) (H-Fr.nat 2) (P-Fr.nat 2) point = true := by
  decide +kernel

end SingularValueBounds.KL.GeneralUpper.Large
""")
    return "".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the maintained sources without writing")
    args = parser.parse_args()
    data = json.loads(DATA.read_text(encoding="utf-8"))
    out = ROOT / "lean" / "SingularValueBounds" / "GeneralUpper"
    with localcontext() as ctx:
        ctx.prec = 48
        files = {
            f"Profile{m}.lean": profile(m, g, rows)
            for m, g, rows in data["profiles"]
        }
        files["ProfileLarge.lean"] = large(data["large"])
    if args.check:
        changed = [
            name for name, source in files.items()
            if not (out / name).exists() or (out / name).read_bytes() != source.encode("utf-8")
        ]
        obsolete = sorted(p.name for p in out.glob("Profile*.lean") if p.name not in files)
        if changed or obsolete:
            raise SystemExit("Outdated general upper profiles: " + ", ".join(changed+obsolete))
        print(f"Checked {len(files)} general upper spectral profiles")
    else:
        out.mkdir(parents=True, exist_ok=True)
        for name, source in files.items():
            (out / name).write_bytes(source.encode("utf-8"))


if __name__ == "__main__":
    main()

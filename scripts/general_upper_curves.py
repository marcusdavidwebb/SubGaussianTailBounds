"""Build input witnesses for the packed spectral derivative test.

No arithmetic here is trusted: Curve.verify checks the input coefficients,
derivative signs, covering intervals and both logarithm witnesses in Lean.
"""

from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb, lcm


class _Polynomial:
    """Power basis with rational coefficients, in increasing degree."""

    def __init__(self, terms):
        self.terms = tuple(terms)

    def __add__(self, other):
        if not isinstance(other, _Polynomial):
            other = _Polynomial([other])
        n = max(len(self.terms), len(other.terms))
        a = self.terms + (0,) * (n - len(self.terms))
        b = other.terms + (0,) * (n - len(other.terms))
        return _Polynomial(x + y for x, y in zip(a, b))

    __radd__ = __add__

    def __mul__(self, other):
        if not isinstance(other, _Polynomial):
            return _Polynomial(other * x for x in self.terms)
        out = [0] * (len(self.terms) + len(other.terms) - 1)
        for i, x in enumerate(self.terms):
            if x:
                for j, y in enumerate(other.terms):
                    if y:
                        out[i + j] += x * y
        return _Polynomial(out)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

    def derivative(self):
        return _Polynomial(i * x for i, x in enumerate(self.terms) if i)

    def at(self, x):
        value = 0
        for c in reversed(self.terms):
            value = x * value + c
        return value

    def bernstein(self, n, a, b):
        """Exact Bernstein coefficients on [a,b] with a common denominator."""
        den = lcm(*(x.denominator for x in self.terms))
        d = lcm(a.denominator, b.denominator)
        left, right = int(a * d), int(b * d)
        # Homogenise in the chart (a+b*t)/(1+t) by Horner evaluation.
        if len(self.terms) > n + 1:
            raise ValueError("degree exceeds packing grade")
        out = [0]
        for k in range(n, -1, -1):
            if k < n:
                out = [left * out[0]] + [
                    left * x + right * y for x, y in zip(out[1:], out)
                ] + [right * out[-1]]
            if k < len(self.terms) and self.terms[k]:
                c = int(self.terms[k] * den) * d ** (n - k)
                out = [v + c * comb(n - k, i) for i, v in enumerate(out)]
        scale = lcm(*(comb(n, i) for i in range(n + 1)))
        return [v * (scale // comb(n, i)) for i, v in enumerate(out)], den * d**n * scale


def _split(values):
    """de Casteljau subdivision with the same scale on both children."""
    left, right = [], []
    while values:
        left.append(values[0] << (len(values) - 1))
        right.append(values[-1] << (len(values) - 1))
        values = [a + b for a, b in zip(values, values[1:])]
    return left, right[::-1]


PRECISION = 10**20


@lru_cache(maxsize=65536)
def _log_witness(x):
    if x == 1:
        return 0
    with localcontext() as ctx:
        ctx.prec = 48
        y = (Decimal(x.numerator) / Decimal(x.denominator)).ln()
        # Leave room for the [3/4] approximant after scaling by 128.
        delta = (1 + abs(y) ** 8) * Decimal("1e-19")
        return int(((y - delta) * PRECISION).to_integral_value(rounding=ROUND_FLOOR))


def _record(*values):
    return "⟨" + ", ".join(str(x) for x in values) + "⟩"


def evidence(lo, hi, t, e, j, h=0, y=0, k=0, weighted=False):
    """Return one Curve.Evidence literal; inputs are integers or Fractions.

    T = a+b*x+c*x²+d*x³+e*x⁴ and E = u+v*x+w*x². The gap D is
    1-x*E. The full formula is Curve.score, with R=E if weighted.
    """
    lo, hi = F(lo), F(hi)
    t, e = tuple(map(F, t)), tuple(map(F, e))
    j, h, y, k = map(F, (j, h, y, k))
    inputs = (*t, *e, j, h, y, k)
    if len(t) != 5 or len(e) != 3 or not 0 <= lo < hi or min(j, y, k) < 0:
        raise ValueError("invalid spectral curve")
    n = 25 if weighted else 16
    scale = lcm(10**12, lo.denominator << 24, hi.denominator << 24,
                *(x.denominator for x in inputs))
    ints = [int(scale * x) for x in inputs]
    bits = (max(scale, *map(abs, ints)).bit_length() + 9) * n
    X, T, E = _Polynomial([0, 1]), _Polynomial(t), _Polynomial(e)
    D = 1 - X * E
    R = E if weighted else _Polynomial([1])
    N = D * R + k * X
    D1, R1, N1 = D.derivative(), R.derivative(), N.derivative()
    num = ((T.derivative() * D * D + (j-y) * D1 * D - h * X * (2*D-X*D1)) * R*R*N
           + y*D*D*(N1*R*R - N*(R1*R+k*(R-X*R1))))
    den = D*D*R*R*N
    numerator, sn = num.bernstein(n, lo, hi)
    denominator, sd = den.bernstein(n, lo, hi)
    numerator = [x * sd for x in numerator]
    denominator = [x * sn for x in denominator]
    dgap = (scale * D - 1).bernstein(4, lo, hi)[0]
    rgap = (scale * R - 1).bernstein(3 if weighted else 0, lo, hi)[0]
    segments = []

    def use(a, b, up, slope):
        x = F(a if up else b, scale)
        d, r = D.at(x), R.at(x)
        dl = _log_witness(d)
        rl = _log_witness(1+k*x/(r*d)) if y else 0
        value = (T.at(x) + j*F(dl, PRECISION) - h*x*x/d
                 + y*(F(rl, PRECISION)-k*x/r))
        if value < 0 or value + F(slope*((b-a) if up else (a-b)), scale**2) < 0:
            return False
        segments.append(_record(b, slope, str(up).lower(), dl, rl))
        return True

    def visit(a, b, u, v, d, r):
        if min(d) >= 0 and min(r) >= 0 and min(v) > 0:
            if min(u) >= 0 and use(a, b, True, 0):
                return
            if max(u) <= 0 and use(a, b, False, 0):
                return
            slope = min(x * scale // z for x, z in zip(u, v))
            if use(a, b, True, slope):
                return
        if (a + b) % 2 or a == b:
            raise ValueError(f"cannot certify [{a}/{scale},{b}/{scale}] for {inputs}")
        mid = (a + b) // 2
        pairs = [_split(s) for s in (u, v, d, r)]
        visit(a, mid, *(pair[0] for pair in pairs))
        visit(mid, b, *(pair[1] for pair in pairs))

    start, last = int(lo * scale), int(hi * scale)
    visit(start, last, numerator, denominator, dgap, rgap)
    return _record(_record(f"2^{bits}", scale), _record(*ints, str(weighted).lower()),
                   start, last, "[" + ", ".join(segments) + "]")

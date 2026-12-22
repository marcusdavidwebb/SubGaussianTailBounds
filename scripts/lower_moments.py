"""Propose witnesses for the certified lower-moment arithmetic.

All inputs and outputs are integers at scale 10**10 except moment orders.
The numerical checks in this module mirror the Lean checker. The certificate
uses no arithmetic supplied by Python without a corresponding Lean check.
"""

from fractions import Fraction
from functools import lru_cache
from math import isqrt


SCALE = 10**10
E_SCALE = 10**14
E_LOWER = 271828182845904


def ceildiv(a, b):
    return (a + b - 1) // b


def up(a, b):
    return ceildiv(a * b, SCALE)


def root(a):
    return isqrt(a * SCALE) + 1


def cube(a):
    return up(a, up(a, a))


@lru_cache(maxsize=None)
def exp_upper(u):
    """Upper endpoint witness, using the exact scaled Padé lower bound."""
    if u == 0:
        return 0
    x = (4 - Fraction(4 * SCALE, u)) / 128
    p = 4 * (210 + x * (90 + x * (15 + x)))
    q = 840 - x * (480 - x * (120 - x * (16 - x)))
    r = (q / p) ** 128
    return ceildiv(r.numerator * SCALE, r.denominator)


def exp_band(u_lo, u_hi):
    if not 0 <= u_lo <= u_hi <= SCALE:
        raise ValueError("the inverse logarithm band must lie in [0,1]")
    if not u_lo:
        return u_lo, u_hi, 0, 0
    return u_lo, u_hi, exp_upper(u_lo), exp_upper(u_hi)


def geometry(box):
    """Return h lower/upper and the mixed form's trace, operator and square caps."""
    m_lo, m_hi, v_lo, v_hi = box
    h_lo = (m_lo * m_lo) // SCALE + v_lo
    h_hi = min(SCALE, up(m_hi, m_hi) + v_hi)
    a = max(0, 2 * SCALE - h_lo - v_lo)
    a0 = max(SCALE, 2 * SCALE - h_hi - v_hi)
    d = ceildiv(up(2 * SCALE + h_hi, 2 * SCALE + h_hi), 8)
    remainder = max(0, 2 * SCALE - h_lo)
    a2 = up(h_hi, up(remainder, remainder))
    return h_lo, h_hi, a, d, a0, a2


@lru_cache(maxsize=20000)
def factors(a, d, a0, a2):
    """Compute the exact integer recurrence, including the second-sum correction."""
    c = max(0, d * a0 // SCALE - a2)
    q, product, odd = a, 1, 1
    values = []
    for j in range(2, 33):
        if q <= 0:
            break
        order = j - 1
        q = max(0, a + 2 * order * d - (2 * order * c * SCALE) // q)
        if q <= 0:
            break
        product *= q
        odd *= 2 * j - 1
        if j >= 3:
            n = 4 * (2 * j) ** (2 * j) * product**2 * E_SCALE ** (2 * j)
            den = SCALE ** (4 * order + 1) * odd**2 * E_LOWER ** (2 * j)
            values.append((order, n, den))
    return values


def higher(a, d, a0, a2, numerator, denominator, band):
    """Find a valid high-order certificate for B=numerator/denominator."""
    lo, hi, el, er = band
    if lo == 0 or numerator <= 0 or denominator <= 0:
        return None
    for k, n, dn in factors(a, d, a0, a2):
        side = n * denominator**k
        rhs = numerator**k * dn
        if side * lo ** (2 * k) * el <= rhs and side * hi ** (2 * k) * er <= rhs:
            return k
    return None


def witness(box, mrw, band):
    """Return (sqrt_h, k_R, k_W); zero k means the closed cubic bound."""
    if len(band) == 2:
        band = exp_band(*band)
    _, h, a, d, a0, a2 = geometry(box)
    m, r, w = mrw
    sqrt_h = root(h)
    sixth = min(up(h, sqrt_h), up(h, h) + 2 * box[3])
    r_closed = 3 * r >= 5 * (SCALE + 6 * h + 8 * sixth)
    w_closed = 81 * w >= 20 * (cube(a) + up(6 * a + 8 * d, a2))
    kr = 0 if r_closed else higher(SCALE, sqrt_h, SCALE, h, r, SCALE, band)
    kw = 0 if w_closed else higher(a, d, a0, a2, 27 * w, 4 * a, band)
    if kr is None or kw is None or not (m * m >= r * SCALE or 3 * m >= 5 * (SCALE + 2 * h)):
        raise ValueError((box, mrw, band[:2], kr, kw))
    return sqrt_h, kr, kw

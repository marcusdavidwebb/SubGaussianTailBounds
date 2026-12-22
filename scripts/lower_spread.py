"""Integer proposals for the affine spread and compression bounds.

The two moment coordinates and the upper reciprocal logarithm use units
of 10^-10. The affine slope and offset use units of 10^-6. The returned
triple is checked by SingularValueBounds.LowerEntropy.spreadOK in Lean.
"""

from math import isqrt

_SCALE = 10**10
_AFFINE = 10**6


def spread(m0: int, m1: int, v0: int, v1: int, uHi: int) -> tuple[int, int, int]:
    """Return (slope, offset, top squared) with upward rounding."""
    if min(m0, v0, uHi) < 0 or m0 > m1 or v0 > v1:
        raise ValueError("Expected ordered nonnegative bounds")
    a, s = _SCALE, _AFFINE
    lo = m0*m0 + a*v0
    hi = m0*m0 + a*v1
    if not lo:
        p, c = s, 0
    else:
        # Least integer p with p² hi ≥ s² a v1.
        p = isqrt((s*s*a*v1-1)//hi) + 1 if v1 else 0
        if p >= s:
            p, c = s, 0
        else:
            numerator = uHi*(p*lo + s*max(0, m1*a-lo))
            c = (numerator + lo*a - 1)//(lo*a)
    upper = min(2*a*a, a*a + 2*(m1*m1+a*v1), 4*max(0, a*a-m0*m0-2*a*v0))
    b2 = (upper + 4*a - 1)//(4*a)
    return p, c, b2

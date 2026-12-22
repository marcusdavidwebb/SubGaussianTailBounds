"""Integer arithmetic for the lower-shift score and floor witnesses."""

UNIT = 10**10
BOX = 10**6


def ceil_div(a, b):
    return -((-a) // b)


def log_bound(n, m):
    """Upper estimate for log(n/m), given n >= m > 0."""
    k = (n // m).bit_length() - 1
    t = (1 << k)*m
    a, b = n - t, n + t
    numerator = 2*sum((45045 // j) * a**j * b**(13-j) for j in range(1, 14, 2))
    return 6931471806*k + 2001 + (numerator*UNIT) // (45045*b**13)


def score(r, uLo, uHi, vLo, M):
    """Least nonnegative g passing scoreCheck; r.bound includes its guard."""
    _, _, theta, w, d, _, bound = r
    c = bound - w*vLo//UNIT - 2*UNIT
    bonus = 0
    if not d:
        c += log_bound(2*M, uLo+uHi) - UNIT
        bonus = (uLo+uHi)*UNIT
    return max(0, ceil_div(4*UNIT**2 + bonus + 2*max(c*uLo, c*uHi), 2*theta))


def floors(r, uLo, uHi, g):
    """Return the two sharp rounded pairs accepted by floorCheck."""
    theta, d = r[2], r[4]
    j = 1 if d else 2
    g1 = ceil_div(g*BOX, UNIT)
    g2 = ceil_div(1000*g*theta*BOX + 71*j*uHi*BOX*UNIT, 1000*UNIT*theta)

    def bounds(u):
        h = (UNIT+g+u)*theta*BOX
        k = j*u*BOX*UNIT
        return (h-k)//(UNIT*theta), (5*h-3*k)//(5*UNIT*theta)

    lo, hi = bounds(uLo), bounds(uHi)
    return (g1, min(lo[0], hi[0])), (g2, min(lo[1], hi[1]))

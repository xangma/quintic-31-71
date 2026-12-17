# /// script
# requires-python = ">=3.12"
# dependencies = ["cypari2==2.2.4"]
# ///
"""Independent replay from the paper's columns. No project imports or Lean inputs.

Use explicit dyadic squares, Hilbert reciprocity, PARI elliptic multiplication
and a Taylor expansion of the differential instead of slope interpolation.
"""

from itertools import product
from math import gcd, prod

from cypari2 import Pari

gp = Pari()
z, y, X = map(gp, ("z", "y", "x"))
DATA = {
    31: (
        1,
        3,
        -1,
        [
            (-1, 0, -1, 0, 0),
            (3, 3, -1, -1, -1),
            (11, -4, -1, -1, 2),
            (-7, 4, -4, 2, -1),
            (0, 1, 0, 0, 0),
            (13, 7, 5, 2, 1),
            (15, 10, 6, 3, 1),
        ],
        [
            ((135904, -96999, 61132, -31279, 11129), 18),
            ((46759532, -33098142, 20595191, -10813172, 4068967), 9),
        ],
        [[133, 193, 27, 195, 32, 129], [107, 183, 131, 32, 172]],
        [
            [380, 797, 887, 538, 585],
            [226, 860, 446, 856, 267],
            [485, 250, 435, 586, 913],
        ],
    ),
    71: (
        21,
        7,
        gp(-373) / 409,
        [
            (3, 1, 1, 0, 1),
            (5, -1, 0, -1, 0),
            (107, -19, -25, 19, 26),
            (-39, -12, -8, 1, -6),
            (2, -1, 0, -1, 0),
            (-3, -1, 1, 1, 0),
            (-81, -24, -29, -2, -18),
        ],
        [
            ((-288697, -85547, -104616, -7489, -64921), 1),
            (
                (
                    7068108324731248,
                    2097132516302258,
                    2559402690521239,
                    180907734635796,
                    1587060852192419,
                ),
                489338641,
            ),
        ],
        [[163, 241, 217, 227, 32, 124], [219, 243, 163, 32, 126]],
        [
            [2842, 1521, 3786, 4880, 3615],
            [1083, 1499, 4681, 371, 977],
            [585, 248, 3094, 40, 4728],
        ],
    ),
}


def parity(n):
    return n.bit_count() % 2


def verify(p):
    gp.set_real_precision(70)
    a, j, slope, columns, companions, expected, log_table = DATA[p]
    c, k = (j + 4) // 5, pow(j, -1, 5)
    assert gp.qfbclassno(-p) == j and a * a + p == 2 ** (j + 2)
    f = (
        z**5
        - 5 * 4**c * z**3
        + 5 * 16**c * z
        - 2 ** (5 * c - j) * (a * a - 2 ** (j + 1))
    )
    nf = gp.bnfinit(f, 1)
    assert nf.bnfcertify() and nf.bnf_get_no() == 1
    assert gp.nfdisc(f) == 16 * 5**5 * p * p
    x = gp.Mod(z, f)
    if p == 31:
        basis = [
            1,
            x**3 / 2 + x * x - 6 * x - 8,
            x,
            x**4 / 2 - 8 * x * x + 4 * x + 16,
            x * x - 8,
        ]
        pi = 2 * x**4 + x**3 / 2 - 24 * x * x + 10 * x
    else:
        e = (x**4 - 64 * x * x - 20 * x + 512) / 84
        basis = [
            1,
            e,
            (x**3 + 4 * x * x - 48 * x - 128) / 42,
            (-(x**3) + 3 * x * x + 48 * x - 96) / 14,
            x - e,
        ]
        pi = x * x / 2 - 16

    def element(row):
        return sum(v * b for v, b in zip(row, basis, strict=True))

    assert list(nf.nf_get_zk()) == [gp(b).lift() for b in basis]
    cols = [gp.Mod(-1, f)] + list(map(element, columns))
    assert all(abs(t.norm()) == 1 for t in cols[:5])
    # Fundamental units can vary. Check the lattice index instead of their order.
    unit_matrix = gp.matconcat([gp.Col(nf.bnfisunit(t)[:4]) for t in cols[1:5]])
    assert abs(unit_matrix.matdet()) == 1
    (two,) = nf.idealprimedec(2)
    (five,) = nf.idealprimedec(5)
    over = nf.idealprimedec(p)
    assert two[2] == five[2] == 5 and sorted(int(q[2]) for q in over) == [1, 2, 2]
    (simple,) = [q for q in over if q[2] == 1]
    for b, q in zip(cols[5:], (two, simple, five)):
        assert nf.idealhnf(b) == nf.idealhnf(q)

    def order(b):
        return nf.nfeltval(b, two)

    assert order(pi**5 / 2 - 1) > 10
    w = cols[5]
    # A unit square modulo w^11 lifts by Hensel. Roots mod w^6 suffice.
    squares = [
        (1 + sum(bit * w**i for i, bit in enumerate(bits, 1))) ** 2
        for bits in product(range(2), repeat=5)
    ]

    def square2(t):
        assert t
        v = int(order(t))
        return v % 2 == 0 and any(order(t / w**v - r) >= 11 for r in squares)

    intervals = []
    for root in gp.polrootsreal(f, precision=256):
        left = gp.floor(root * 10**44) / gp(10**44)
        right = left + gp(1) / 10**44
        assert gp.polsturm(f, [left, right]) == 1
        assert not intervals or intervals[-1][1] < left
        intervals.append((left, right))
    assert len(intervals) == 5

    def signs(t):
        h = t.lift()
        if h.type() != "t_POL":
            return [int(h < 0)] * 5
        assert all(gp.polsturm(h, [l, r]) == 0 for l, r in intervals), (
            h,
            [gp.polsturm(h, [l, r]) for l, r in intervals],
        )
        return [int(h.subst(z, l) < 0) for l, _ in intervals]

    real = [
        sum(int(bit) << i for i, bit in enumerate(row))
        for row in zip(*map(signs, cols))
    ]
    allowed = [
        [int((k * i + r) % 5 in (2, 3)) for i in (2, 3, 1, 4, 0)] for r in range(5)
    ]
    masks = [m for m in range(32) if [parity(m & r) for r in real] in allowed]
    assert masks == ([4, 20, 23, 24, 31] if p == 31 else [8, 12, 19, 23, 24, 28])

    def unit(m):
        return prod(b for i, b in enumerate(cols) if m >> i & 1)

    survivors = [
        (m, d)
        for m in masks
        for d in range(0, 8, 2)
        if square2((1 + d / pi**2) / unit(m))
    ]
    assert survivors == [(24 if p == 31 else 23, 2)]
    u = unit(survivors[0][0])
    assert u.norm() == 1
    D = p * u
    print(p, "real", masks, "dyadic", survivors)

    def pairing(t, q):
        if q is not None:
            bits = [nf.nfhilbert(b, t, q) < 0 for b in cols]
        else:
            # Only one place above 2. Replace its symbol by the product elsewhere.
            primes = {5, p} | {int(r) for r in abs(t.norm()).factor()[0] if r != 2}
            odd = [v for r in primes for v in nf.idealprimedec(r)]
            bits = [
                prod(nf.nfhilbert(b, t, v) for v in odd)
                * (-1) ** sum(i * j for i, j in zip(signs(b), signs(t)))
                < 0
                for b in cols
            ]
        return sum(int(bit) << i for i, bit in enumerate(bits))

    probes = (
        [4 * (1 + w + w**3), 1 + w**2 + w**7]
        if p == 31
        else [w**2 * (1 + w**2 + w**4), 1 + w**7 + w**8]
    )
    for delta, probe, want in zip((-10, 5), probes, expected):
        alpha = delta * D
        dual = alpha**2 - 20 * D**2

        def rhs(t, alpha=alpha, dual=dual):
            return t * (t * t - 2 * alpha * t + dual)

        rows = [r for r, b in zip(real, signs(alpha)) if b]
        for q in over:
            rows.append(pairing(dual, q))
            if q[2] == 1:
                for i in range(1, 5 * p):
                    t = i * D
                    if rhs(t) and nf.nfislocalpower(q, rhs(t), 2):
                        rows.append(pairing(t, q))
        assert square2(rhs(probe))
        rows += [pairing(dual, five), pairing(dual, None), pairing(probe, None)]
        span = {0}
        used = []
        for r in rows:
            if r not in span:
                used.append(r)
                span |= {m ^ r for m in span}
        assert used == want, (used, want)
        keep = [m for m in range(256) if all(not parity(r & m) for r in used)]
        assert len(keep) == (4 if delta == -10 else 8)
        print(p, delta, "rows", used, "classes", keep)

    # Global ordinates are determined up to one sign per row, never per place.
    T = x / 2**c
    L = T * T - 2 if k == 2 else T**3 - 3 * T
    M = -p * a * (T if k == 2 else T * T - 1) / (2**j * (T**4 - 3 * T * T + 1))
    assert p * L**2 + M**2 == 4 * p
    xs = [5 * u * ((M - p * L * slope) / (L + M * slope)) ** 2]
    for vec, den in companions:
        t = element(vec) / den
        assert nf.nfeltissquare(t * (t * t + 5 * D * t + 5 * D * D))
        xs.append(t + 5 * D + 5 * D * D / t)
    points = []
    for t in xs:
        rhs = t * (t * t - 10 * D * t + 5 * D * D)
        ordinate = gp.nffactor(nf, X**2 - rhs)[0, 0].polcoef(0)
        assert ordinate**2 == rhs
        points.append((t, ordinate))
    s = gp.Mod(y, y * y + p)
    one = gp(f"1+O({p}^30)")
    lam = (a + s) / (a - s)
    r0 = min(i for i in range(2, p) if pow(i, 5, p) == 1)

    def fifth(t, b):
        b = one * b
        for _ in range(8):
            b = (4 * b + t / b**4) / 5
        return b

    beta = fifth(lam, 1)
    zeta = fifth(1, r0)

    def coordinates(t):
        result = []
        for i in (0, 1):
            coef = t.lift().polcoef(i, y)
            assert coef.padicprec(p) >= 2 and coef.valuation(p) >= 0
            result.append(int(coef.lift()) % (p * p))
        return result

    rows = [[] for _ in points]
    derivatives = [[] for _ in range(4)]
    for i in range(3):
        root = beta * zeta**i
        xi = 2**c * (root + 1 / root)

        def embed(t, xi=xi):
            return t.lift().subst(z, xi)

        ell, m, v = map(embed, (L, M, u))
        assert coordinates(f.subst(z, xi)) == [0, 0]
        assert coordinates(ell - root**k - root ** (-k)) == [0, 0]
        assert coordinates(m / s - root**k + root ** (-k)) == [0, 0]
        curve = gp.ellinit([0, 10 * v, 0, 5 * v * v, 0])
        V = coordinates(v)[0] % p
        size = int(gp.ellcard(gp.ellinit([0, 10 * V, 0, 5 * V * V, 0], p)))
        assert size % p
        for row, (xx, yy) in zip(rows, points):
            P = [embed(xx) / s**2, embed(yy) / s**3]
            tx, ty = gp.ellmul(curve, P, size)
            tau = -tx / ty
            assert coordinates(tau)[0] % p == 0
            log = (tau + 10 * v * tau**3 / 3) / (size * s)
            pair = coordinates(log)
            assert i or pair[1] == 0
            row.extend(pair if i else pair[:1])

        # Integrate the derivative through h^3. The omitted integral is
        # divisible by s^4, including the terms whose index is a multiple of p.
        h = X + gp("O(x^4)")
        den = ell + m * (slope + h)
        U = (m / s + s * ell * (slope + h)) / den
        U0 = U.polcoef(0)
        assert any(d % p for d in coordinates(U0))
        V0 = embed(points[0][1]) / s**3 / U0
        assert coordinates(V0)[0] % p
        abscissa = 5 * v * U**2
        radicand = 5 * v * (abscissa**2 + 10 * v * abscissa + 5 * v * v)
        assert coordinates(V0**2 - radicand.polcoef(0)) == [0, 0]
        series = V0
        for _ in range(2):
            series = (series + radicand / series) / 2
        differential = 20 * v / (den**2 * series)
        for j0, row in enumerate(derivatives):
            pair = coordinates(differential.polcoef(j0) / (j0 + 1))
            assert i or pair[1] == 0
            row.extend(pair if i else pair[:1])
    for i, (row, target) in enumerate(zip(rows, log_table)):
        if row != target:
            rows[i] = [(-r) % (p * p) for r in row]
            if i == 0:
                derivatives = [[(-r) % (p * p) for r in line] for line in derivatives]
        assert rows[i] == target, (rows[i], target)
    print(p, "logarithms", rows, "Taylor", derivatives)

    assert all(r % p == 0 for line in derivatives[2:] for r in line)
    A = gp.matrix(3, 3, [row[i] for row in rows for i in (0, 1, 3)])
    B = gp.matrix(3, 2, [row[i] for row in rows for i in (2, 4)])
    det = int(A.matdet()) % p
    assert det == (12 if p == 31 else 53)
    J = gp.lift(gp.Mod(A, p * p) ** (-1) * B)
    print(p, "det", det, "J", J)

    def evaluate(h):
        return [
            sum(x0 * h**j for j, x0 in enumerate(col)) % (p * p)
            for col in zip(rows[0], *derivatives)
        ]

    samples = [evaluate(h) for h in (1, 2, 3)]
    print(p, "samples", samples)
    assert samples == (
        [[557, 98, 416, 421, 919], [362, 670, 728, 707, 820], [849, 405, 149, 1, 474]]
        if p == 31
        else [
            [291, 1312, 1695, 1318, 4561],
            [4911, 4085, 3392, 2229, 3224],
            [88, 4870, 2558, 2998, 527],
        ]
    )

    def residual(row, e1, e2, mod):
        a0, a1, b1, a2, b2 = row
        result = gp([e1 * b1, e2 * b2]) - gp([a0, e1 * a1, e2 * a2]) * J
        return tuple(int(d) % mod for d in result)

    roots = []
    for h, e1, e2 in product(range(p), (1, -1), (1, -1)):
        if residual(evaluate(h), e1, e2, p) != (0, 0):
            continue
        deriv = [a + 2 * h * b for a, b in zip(*derivatives[:2])]
        roots.append((h, e1, e2, residual(deriv, e1, e2, p)))
        lifts = [
            d
            for d in range(p)
            if residual(evaluate(h + p * d), e1, e2, p * p) == (0, 0)
        ]
        assert lifts == ([0] if h == 0 else [])
    assert roots == (
        [(0, 1, 1, (23, 19)), (3, -1, -1, (6, 21))] if p == 31 else [(0, 1, 1, (40, 8))]
    )
    if p == 31:
        assert residual(evaluate(3), -1, -1, p * p) == (620, 31)
    print(p, "roots and derivatives", roots)
    # Recover the integers from the slope without using the printed constants.
    value = (lam**k * (1 + s * slope) ** 5).lift()
    ratio = abs(value.polcoef(0) / value.polcoef(1))
    V = int(gp.sqrtint(ratio.numerator()))
    Y = int(ratio.denominator())
    assert V * V == ratio.numerator() and gcd(V, p * Y) == 1
    total = V**4 + p * Y**2
    Z = int(gp.sqrtnint(total, 5))
    assert Z % 2 == 0 and Z**5 == total and Y % p
    assert (V, Y, Z) == ((1, 1, 2) if p == 31 else (44059, 1107503003, 9810))
    print(p, "recovered", V, Y, Z)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for prime in DATA:
        verify(prime)

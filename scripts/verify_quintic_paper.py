# /// script
# requires-python = ">=3.12"
# dependencies = ["cypari2==2.2.4"]
# ///
"""Reproduce the two quintic cases from the real and dyadic tests onwards.

Run with uv run scripts/verify_quintic_paper.py at the repository root.
The enumeration below uses neither previously stored Hilbert-symbol tables
nor a preliminary list of allowed square classes.
"""

import re
from math import gcd, prod
from pathlib import Path

from cypari2 import Pari

p = Pari()
p.allocatemem(256000000, silent=True)

LEAN = Path(__file__).resolve().parents[1] / "Quintic"
# Each pair (k, mask) encodes π^k times the sum of the indicated powers of π.
SAMPLES = {31: ((0, 11), (0, 133)), 71: ((2, 21), (0, 385))}
COMPANION = {
    31: [
        ([135904, -96999, 61132, -31279, 11129], 18),
        ([46759532, -33098142, 20595191, -10813172, 4068967], 9),
    ],
    71: [
        ([-288697, -85547, -104616, -7489, -64921], 1),
        (
            [
                7068108324731248,
                2097132516302258,
                2559402690521239,
                180907734635796,
                1587060852192419,
            ],
            489338641,
        ),
    ],
}
SLOPE = {31: (1, -1), 71: (409, -373)}


def signature_rows(g, units, m):
    # Real approximations only suggest disjoint intervals. Certify by rational
    # sign changes for all m roots and Sturm counts for each unit polynomial.
    p.set_real_precision(70)
    scale = 2**160
    rows = []
    last = None
    for root in p.polrootsreal(g, precision=256):
        lo = (root * scale).floor() / scale
        hi = lo + p(1) / scale
        assert (last is None or last < lo) and g(lo) * g(hi) < 0
        last = hi
        row = 0
        for i, unit in enumerate(units):
            f = unit.lift()
            assert f(lo) and f(hi) and not p.polsturm(f, [lo, hi])
            if f(lo) < 0:
                row |= 1 << i
        rows.append(row)
    assert len(rows) == m
    return rows


def dyadic_root(nf, g, m, j, c, prime):
    # Start at a uniformizer, then Newton-lift the unit correction modulo 16.
    e = pow(-j, -1, m)
    pi = p.Mod(p("x"), g) ** e / 2 ** (((m * c - j) * e - 1) // m)
    assert nf.nfeltval(pi, prime) == 1
    for _ in range((2 * m).bit_length()):
        pi *= 1 - (pi**m / 2 - 1) / m
        coords = p.Mod(nf.nfalgtobasis(pi), 16)
        pi = nf.nfbasistoalg(p.Col([x.lift() for x in coords]))
        if nf.nfeltval(pi**m / 2 - 1, prime) > 2 * m:
            return pi
    raise AssertionError("insufficient dyadic precision")


def generator(nf, P):
    u = nf.nfbasistoalg(nf.bnfisprincipal(P)[1])
    assert nf.nfeltval(u, P) == 1 and abs(u.norm()) == int(P[0]) ** int(P[3])
    return u


def sieve(nf, w, u, columns, signs, over, two, c, sample):
    D = w * u
    a, b = c * D, 5 * D**2
    aa, bb = -2 * a, a**2 - 4 * b
    n = len(columns)
    # Keep a basis of the local conditions over the two-element field.
    rows = []
    candidates = list(range(1 << n))

    def add(mask):
        keep = [i for i in candidates if (i & mask).bit_count() % 2 == 0]
        if len(keep) < len(candidates):
            rows.append(mask)
            candidates[:] = keep

    def test(Q, x):
        add(sum(1 << i for i, e in enumerate(columns) if nf.nfhilbert(e, x, Q) == -1))

    def point(Q, x):
        rhs = x * (x**2 + aa * x + bb)
        if rhs and nf.nfislocalpower(Q, rhs, 2):
            test(Q, x)
            return True
        return False

    for row in signs:
        if bool(row >> n) == (c == 5):
            add(row % (1 << n))
    for Q in over:
        test(Q, bb)
        if Q[2] == 1 and Q[0] != 5:
            for k in range(1, 5 * int(Q[0])):
                point(Q, k * D)
    test(two, bb)
    k, mask = sample
    pi = columns[5]
    x = pi**k * sum(pi**z for z in range(mask.bit_length()) if (mask >> z) & 1)
    # Convert the first abscissa on E_5 to the isogenous model.
    if w == 31 and c == -10:
        x *= 4
    assert point(two, x)
    assert len(candidates) == 1 << (n - len(rows))
    print(w, c, "independent rows", rows)
    return candidates


def bounds(w, g, nf, cols, u):
    (two,) = nf.idealprimedec(2)
    over = [Q for q in [w, 5] for Q in nf.idealprimedec(q)]
    assert sorted((int(Q[2]), int(Q[3])) for Q in over) == [
        (1, 1),
        (2, 1),
        (2, 1),
        (5, 1),
    ]
    signs = [1 + 2 * z for z in signature_rows(g, cols[1:] + [u], 5)]
    for c, sample in zip((-10, 5), SAMPLES[w], strict=True):
        keep = sieve(nf, w, u, cols, signs, over, two, c, sample)
        assert len(keep) == (4 if c == -10 else 8)

        def elt(i):
            return prod(
                (x for j, x in enumerate(cols) if i >> j & 1), start=p.Mod(1, g)
            )

        assert all(nf.nfeltissquare(elt(i)) == (i == 0) for i in keep)

        def label(v, keep=keep):
            (result,) = [i for i in keep if nf.nfeltissquare(v / elt(i))]
            return result

        torsion = label(5)
        labels = [torsion]
        if c == 5:
            labels.extend(label(nf.nfbasistoalg(p.Col(z)) / n) for z, n in COMPANION[w])
        else:
            labels.append(label(5 * u))
        generated = {0}
        for t in labels:
            generated |= {k ^ t for k in generated}
        assert sorted(generated) == keep
        print(w, c, "survivors", keep, "generated by", labels)


def points(w, g, nf, L, M, u):
    D = w * u
    a, b = SLOPE[w]
    xs = [5 * u * ((M * a - w * L * b) / (L * a + M * b)) ** 2]
    for vec, n in COMPANION[w]:
        x = nf.nfbasistoalg(p.Col(vec)) / n
        assert nf.nfeltissquare(x * (x * x + 5 * D * x + 5 * D**2))
        xs.append(x + 5 * D + 5 * D**2 / x)
    X, Y = p("x"), p("y")
    for x in xs:
        rhs = x * (x * x - 10 * D * x + 5 * D**2)
        f = p.nffactor(g.subst(X, Y), X**2 - rhs.lift().subst(X, Y))
        y = p.Mod(f[0, 0].polcoef(0).lift().subst(Y, X), g)
        assert y * y == rhs
        yield x, y


class R:
    """a+b*s, s²=-q. Work modulo s^10 and retain at least s^6 after scaling."""

    @classmethod
    def reset(cls, q):
        cls.q = q
        cls.mod = q**5

    def __init__(self, a, b=0):
        self.a = a % self.mod
        self.b = b % self.mod

    def __add__(self, y):
        if not isinstance(y, R):
            y = R(y)
        return R(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return R(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, R):
            y = R(y)
        return R(self.a * y.a - self.q * self.b * y.b, self.a * y.b + self.b * y.a)

    __rmul__ = __mul__

    def inv(self):
        return R(self.a, -self.b) * pow(self.a**2 + self.q * self.b**2, -1, self.mod)

    def __truediv__(self, y):
        return self * (y if isinstance(y, R) else R(y)).inv()

    def __rtruediv__(self, y):
        return self.inv() * y

    def __pow__(self, n):
        if n == 0:
            return R(1)
        if n < 0:
            return self.inv() ** (-n)
        a = self ** (n // 2)
        return a * a * (self if n % 2 else 1)

    def v(self):
        return min(
            (
                2 * i + j
                for i in range(5)
                for j, a in enumerate([self.a, self.b])
                if a % self.q ** (i + 1)
            ),
            default=10,
        )

    def ds(self, n=1):
        a = self
        for _ in range(n):
            assert a.a % self.q == 0
            a = R(a.b, -(a.a // self.q))
        return a

    def sqrt(self):
        assert self.v() == 0
        a = R(next(i for i in range(self.q) if (i * i - self.a) % self.q == 0))
        for _ in range(4):
            a = (a + self / a) / 2
        assert (a * a - self).v() == 10
        return a


def ev(f, z):
    r = R(0)
    for v in f.lift().Vec():
        r = r * z + int(p.Mod(v, R.mod).lift())
    return r


def affine_log(X, Y, u):
    """Use affine addition until the sum reduces to infinity."""
    A = 10 * u
    B = 5 * u**2
    assert (Y**2 - X * (X**2 + A * X + B)).v() >= 6
    x, y = X, Y
    for n in range(2, 2 * R.q + 1):
        if n == 2:
            a, b = 3 * x**2 + 2 * A * x + B, 2 * y
        else:
            a, b = y - Y, x - X
        if b.v() > 0:
            assert a.v() == 0
            r = b / a
            t = r * (1 - r * r * (A + x + X)) / (1 - r * r * (A + 2 * x + X) + r**3 * y)
            return t, n
        slope = a / b
        x2 = slope * slope - A - X - x
        x, y = x2, slope * (x - x2) - y
    raise AssertionError


def log_pair(X, Y, Z, u):
    if Z.v():
        assert Z.v() == 1 and Y.v() == 0
        t, n = -X * Z / Y, 1
    else:
        t, n = affine_log(X, Y, u)
    assert t.v() > 0 and n % R.q
    r = ((t + 10 * u * t**3 / 3) / n).ds()
    a, b = r.a % R.q**2, r.b % R.q**2
    return [a, b]


def logs(w, g, j, c, L, M, u, pts):
    R.reset(w)
    s = R(0, 1)
    a = 1 if w == 31 else 21
    assert a * a + w == 2 ** (j + 2)
    lam = (a + s) / (a - s)
    beta = R(1)
    zeta = R(next(i for i in range(2, w) if pow(i, 5, w) == 1))
    for _ in range(4):
        beta = (4 * beta + lam / beta**4) / 5
        zeta = (4 * zeta + 1 / zeta**4) / 5
    assert (beta**5 - lam).v() == (zeta**5 - 1).v() == 10
    rows = [[] for _ in range(6)]
    a, b = SLOPE[w]
    z0 = R(b) / a
    for i in range(3):
        root = beta * zeta**i
        xi = 2**c * (root + 1 / root)
        assert ev(g, xi).v() == 10
        l, m, v = [ev(t, xi) for t in [L, M, u]]
        r = root ** pow(j, -1, 5)
        assert (l - r - 1 / r).v() == (m - s * (r - 1 / r)).v() == 10
        assert l.v() == v.v() == 0 and m.v() > 0
        for k, (x, y) in enumerate(pts):
            X, Y = ev(x, xi), ev(y, xi)
            if X.v() == 0:
                assert i == 0 and k != 0
                Z = s
            else:
                X, Y, Z = X.ds(2), Y.ds(3), R(1)
            if k == 0:
                ref = X, Y
            vec = log_pair(X, Y, Z, v)
            if not i:
                assert not vec[1]
            rows[k] += vec if i else vec[:1]
        for h in range(4):
            z = z0 + h
            U = (m - w * l * z).ds() / (l + m * z)
            X = 5 * v * U**2
            V = (5 * v * (X**2 + 10 * v * X + 5 * v**2)).sqrt()
            if not h:
                assert (ref[0] - X).v() >= 6
                sign = 1 if (ref[1] - U * V).v() >= 6 else -1
                assert (ref[1] - sign * U * V).v() >= 6 and U.v() <= 1
                initial = V
                continue
            assert (V - initial).v() > 0
            vec = log_pair(X, sign * U * V, R(1), v)
            if not i:
                assert not vec[1]
            rows[h + 2] += vec if i else vec[:1]
    print(w, "log rows", rows)
    table(w, rows)


def table(w, rows):
    mat = p.matrix(3, 5, [v for row in rows[:3] for v in row]) * p.Mod(1, w * w)
    T = p.matrix(3, 3, [v for r in rows[:3] for v in [r[0], r[1], r[3]]]) * p.Mod(
        1, w * w
    )
    H = T**-1 * mat
    determinant = int(T.matdet().lift()) % w
    assert determinant == {31: 12, 71: 53}[w]
    print(w, "determinant mod p", determinant)

    def residual(vec):
        out = p.Vec(vec) - p.Vec([vec[0], vec[1], vec[3]]) * H
        return [int(out[i].lift()) for i in (2, 4)]

    lin = [
        (4 * b - c - 3 * a) * pow(2, -1, w) % w
        for a, b, c in zip(rows[0], rows[3], rows[4], strict=True)
    ]
    quad = [
        (c - 2 * b + a) * pow(2, -1, w) % w
        for a, b, c in zip(rows[0], rows[3], rows[4], strict=True)
    ]
    hits = []
    for j in range(w):
        for tag in range(4):
            sig = [1] + [(-1) ** (tag % 2)] * 2 + [(-1) ** (tag // 2)] * 2
            cand = [
                s * (a + j * b + j * j * c)
                for s, a, b, c in zip(sig, rows[0], lin, quad, strict=True)
            ]
            if any(v % w for v in residual(cand)):
                continue
            hits.append(4 * j + tag)
            der = [
                x % w
                for x in residual(
                    [
                        s * (b + 2 * j * c)
                        for s, b, c in zip(sig, lin, quad, strict=True)
                    ]
                )
            ]
            assert der != [0, 0]
            if j:
                assert j == 3 and w == 31
                v = residual([s * a for s, a in zip(sig, rows[5], strict=True)])
                assert all(
                    any((a + w * i * b) % (w * w) for a, b in zip(v, der, strict=True))
                    for i in range(w)
                )
                print(w, "second digit", v, der)
            else:
                print(w, "simple root", der)
    assert hits == ([0, 15] if w == 31 else [0])
    # Compare each computed row with the coefficients used in the proof.
    assert rows[:3] == coefficients("Residues", "rows", w, 5)
    assert [lin] == coefficients("Residues", "lin", w, 5)
    assert [quad] == coefficients("Residues", "quad", w, 5)
    if w == 31:
        assert [rows[5]] == coefficients("Residues", "third", None, 5)


def coefficients(module, name, w, width):
    """Read one literal Lean table, in ascending power order for field elements."""
    source = (LEAN / f"{module}.lean").read_text(encoding="utf-8")
    block = source.split(f"\ndef {name} :", 1)[1].split("\ndef ", 1)[0]
    if w is None:
        values = block.split(":=", 1)[1]
    else:
        values = block.split(f"| p{w} =>", 1)[1].split("|", 1)[0]
    numbers = list(map(int, re.findall(r"-?\d+", values)))
    assert len(numbers) % width == 0
    return [numbers[i : i + width] for i in range(0, len(numbers), width)]


def compare_points(w, g, pts, L, M, u):
    xi = p.Mod(p("x"), g)
    for value, num, den in (
        (L, "ellNum", "denL"),
        (M, "muNum", "denM"),
        (u, "unitNum", "denU"),
    ):
        (terms,) = coefficients("Points", num, w, 5)
        ((d,),) = coefficients("Points", den, w, 1)
        assert d > 0 and value * d == sum(t * xi**i for i, t in enumerate(terms))
    xs = coefficients("Points", "numX", w, 5)
    ys = coefficients("Points", "numY", w, 5)
    ds = coefficients("Points", "denP", w, 1)
    for (x, y), a, b, (d,) in zip(pts, xs, ys, ds, strict=True):
        assert d > 0
        assert x * d == sum(t * xi**i for i, t in enumerate(a))
        assert y * d == sum(t * xi**i for i, t in enumerate(b))


# Masks after the real tests, then the unique class at two.
WANTED = {31: ([4, 20, 23, 24, 31], 24), 71: ([8, 12, 19, 23, 24, 28], 23)}


def check_recovery(w, j):
    """Check both the oriented ratios and the primitive integral solutions."""
    s = p.Mod(p("x"), p("x^2") + w)
    if w == 31:
        a, factor, scalar = 1, 97 - 15 * s, 2**17
        V, Y, Z, sign = 1, 1, 2, -1
    else:
        a, factor, scalar = 21, 2761495 - 374661 * s, -(2**47)
        V, Y, Z, sign = 44059, 1107503003, 9810, 1
    lam = (a + s) / (a - s)
    assert (lam ** pow(j, -1, 5) / factor).lift().poldegree() == 0
    A, B = SLOPE[w]
    assert factor * (A + B * s) ** 5 == scalar * (V**2 + sign * Y * s)
    assert gcd(V, w * Y) == 1 and Z % 2 == 0 and Y % w
    assert V**4 + w * Y**2 == Z**5


def replay():
    p.setrand(1)
    print("PARI", p.version())
    for w, j, c, g in (
        (31, 3, 1, p("x^5 - 20*x^3 + 80*x + 60")),
        (71, 7, 2, p("x^5 - 80*x^3 + 1280*x - 1480")),
    ):
        check_recovery(w, j)
        nf = p.bnfinit(g, 1)
        assert nf.bnfcertify() == 1 and nf.bnf_get_no() == 1
        (two,) = nf.idealprimedec(2)
        (five,) = nf.idealprimedec(5)
        assert two[2] == five[2] == 5
        assert int(p.nfdisc(g)) == 2**4 * 5**5 * w**2
        (simple,) = [q for q in nf.idealprimedec(w) if q[2] == 1]
        units = list(nf.bnf_get_fu())
        assert len(units) == 4
        cols = [p.Mod(-1, g)] + units + [generator(nf, q) for q in (two, simple, five)]
        pi = dyadic_root(nf, g, 5, j, c, two)
        print("coefficient", w, "field", g, "dyadic approximation", pi.lift())
        for i, e in enumerate(cols):
            print(i, nf.nfalgtobasis(e), e.lift())
        print("basis", nf.nf_get_zk())
        T = p.Mod(p("x"), g) / 2**c
        L = T**2 - 2 if w == 31 else T**3 - 3 * T
        M = -w * (1 if w == 31 else 21) * (T if w == 31 else T**2 - 1)
        M /= 2**j * (T**4 - 3 * T**2 + 1)
        assert M**2 + w * L**2 == 4 * w
        sig = signature_rows(g, units, 5)
        signs = [
            [5 < 4 * ((pow(j, -1, 5) * i + a) % 5) < 15 for i in (2, 3, 1, 4, 0)]
            for a in range(5)
        ]
        candidates = []
        real = []
        for mask in range(32):
            if [((mask & (2 * r + 1)).bit_count()) % 2 for r in sig] not in signs:
                continue
            real.append(mask)
            u = prod(
                (e for i, e in enumerate(cols[:5]) if mask >> i & 1), start=p.Mod(1, g)
            )
            assert u.norm() == 1
            for z in (0, 2, 4, 6):
                if nf.nfislocalpower(two, (1 + z / pi**2) / u, 2):
                    candidates.append((mask, z, u))
        print("real", real, "dyadic", candidates)
        (result,) = candidates
        mask, z, u = result
        assert (real, mask) == WANTED[w] and z == 2
        bounds(w, g, nf, cols, u)
        pts = list(points(w, g, nf, L, M, u))
        compare_points(w, g, pts, L, M, u)
        logs(w, g, j, c, L, M, u, pts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError(
            "Run with assertions enabled. Remove -O and unset PYTHONOPTIMIZE."
        )
    replay()
    print("Both cases agree with the Lean point and residue tables.")

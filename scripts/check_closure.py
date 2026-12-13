#!/usr/bin/env python3
"""Build actual terms for the finite upper bounds and enumerate signed Pell stages."""

from dataclasses import dataclass
from functools import cache
from itertools import count, product
from math import gcd, isqrt


if not __debug__:
    raise SystemExit("Checks require Python assertions.")


def iq(x, y):
    return x // y if y else x


@dataclass(frozen=True, eq=False)
class Term:
    op: str
    args: tuple = ()

    @property
    def height(self):
        return 1 + max(t.height for t in self.args) if self.args else 0

    def eval(self, a):
        if self.op == "X":
            return a
        if self.op in ("0", "1"):
            return int(self.op)
        x, y = (t.eval(a) for t in self.args)
        if self.op == "+":
            return x + y
        assert self.op == "/"
        return iq(x, y)

    def __add__(self, other):
        return Term("+", (self, other))

    def __floordiv__(self, other):
        return Term("/", (self, other))


X, ZERO, ONE = Term("X"), Term("0"), Term("1")
TINY = ZERO, ONE, ONE + ONE


@cache
def radix(i):
    return 2 if i < 3 else radix(i - 1) * radix(i - 3)


def budget(a):
    return next(k for k in count() if a < radix(k)**2)


@cache
def reciprocal(h):
    """The quotient by R_(h+2) is needed as early as time h+2."""
    if h == 0:
        return X // TINY[2]
    return reciprocal(h - 1) // digit(h - 1, radix(h - 1))


@cache
def digit(h, n):
    assert 0 <= n <= radix(h)
    if n <= 2:
        return TINY[n]
    if n <= radix(h - 1):
        return digit(h - 1, n)
    q, r = divmod(n, radix(h - 1))
    return X // (reciprocal(h - 3) // digit(h - 3, q)) + digit(h - 1, r)


def interval(a, n, k):
    assert 0 <= n <= a < radix(k)**2
    prefix = ZERO
    if n >= a // 2:
        prefix = X // TINY[2]
        n -= a // 2
    for i in range(k + 1):
        assert prefix.height <= i + 5 and (n - 1) * radix(i) <= a
        if n == 0:
            return prefix
        if (n - 1)**2 <= a:
            return prefix + (digit(k, n - 1) + ONE)
        assert i < k
        if (n - 1) * radix(i + 1) > a:
            q = a // n
            assert q*q <= a and radix(i) <= q + 1 <= radix(i + 1)
            prefix = prefix + X // (digit(i + 1, q) + ONE)
            n -= a // (q + 1)
    raise AssertionError("residual survived the last scale")


def divisor(a, d, k):
    assert 0 < d <= a and a % d == 0
    return digit(k, d) if d*d <= a else X // digit(k, a // d)


def separator(n, k):
    if n == 0:
        return X, ZERO
    s = isqrt(n)
    q, r = divmod(n, s)
    return ((X + digit(k, s - 1 - r)) // digit(k, s),
            digit(k, s) + TINY[q - s])


def lookup(points, k):
    """A finite gcd table. Each test and each leaf reads one coordinate."""
    x = points[0]
    if len(points) == 1:
        t = divisor(x[0], gcd(*x), k)
        return t.height, lambda z: t.eval(z[0])
    i = next(i for i in (0, 1) if any(z[i] != x[i] for z in points))
    p, q = separator(min(z[i] for z in points), k)

    def test(z):
        return p.eval(z[i]) == q.eval(z[i])

    yes, no = [z for z in points if test(z)], [z for z in points if not test(z)]
    assert yes and no
    hy, fy = lookup(yes, k)
    hn, fn = lookup(no, k)
    return max(p.height, q.height, hy, hn), lambda z: fy(z) if test(z) else fn(z)


def check_terms():
    terms = divisors = 0
    for a in range(257):
        k = budget(a)
        for n in range(a + 1):
            t = interval(a, n, k)
            assert t.height <= k + 6 and t.eval(a) == n
            terms += 1
            if n > 0 and a % n == 0:
                t = divisor(a, n, k)
                assert t.height <= k + 3 and t.eval(a) == n
                divisors += 1
    print(f"Checked {terms} interval terms and {divisors} divisor terms through 256.")
    # Straddle radix changes. Reuse the same term on three different anchors.
    digits = 0
    for h in range(13):
        r = radix(h)
        t = reciprocal(h)
        a = radix(h + 2)**2 + 13
        assert t.height <= h + 2 and t.eval(a) == a // radix(h + 2)
        for n in sorted({0, 1, 2, r//3, r//2, r-1, r}):
            s = digit(h, n)
            assert s.height <= h + 2
            for a in (n*n, n*n + 1, r**3 + 17):
                assert s.eval(a) == n
            digits += 1
    print(f"Checked {digits} digit terms on three anchors each and 13 reciprocal terms.")
    for n in range(257):
        p, q = separator(n, budget(256))
        assert max(p.height, q.height) <= budget(256) + 4
        assert all((p.eval(a) == q.eval(a)) == (n == a) for a in range(n, 258))
    points = list(product(range(1, 19), repeat=2))
    h, f = lookup(points, budget(18))
    assert h <= budget(18) + 4 and all(f(z) == gcd(*z) for z in points)
    print(f"Checked 257 separating tests and one gcd table of arithmetic depth {h} on {len(points)} pairs.")


def check_pell():
    x, y = 3, 2
    bound = 1
    for j in range(4):
        target = 2 * 128**(3**j)
        assert target == 256 * bound**2
        while y < target:
            x, y = 3*x + 4*y, 2*x + 3*y
        assert x*x == 2*y*y + 1 and x + 1 <= 15 * target
        g = gcd(x + 1, y)
        assert x + 1 <= 2*g*g and g*g <= 2*(x + 1)
        values = {0, 1, x + 1, y}
        for _ in range(j):
            new = set()
            for u, v in product(values, repeat=2):
                q = iq(u, v)
                new.update((u + v, u - v, q, u - v*q))
            values.update(new)
        assert all(abs(z) <= bound or y <= 6 * bound * abs(z) for z in values)
        assert g not in values
        print(f"Pell stage {j} on {y.bit_length()}-bit y has {len(values)} values and omits the gcd.")
        bound = 128 * bound**3


if __name__ == "__main__":
    check_terms()
    check_pell()

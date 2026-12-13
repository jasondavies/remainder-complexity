#!/usr/bin/env python3
"""Exact tests for the discrete moment supplement and weighted graph corollary."""
from fractions import Fraction
from math import gcd, lcm

from check_packed_divisors import evaluate, shortest


def mixed(x, y, dx=0, dy=1, pierce=False, product=1, scale=1):
    assert x > y > 0 and abs(dx) <= abs(dy)
    assert dx * dy <= 0 or pierce
    q, r = divmod(x, y)
    assert q >= (2 if pierce else 1)
    dr = dx - q * dy
    assert q * abs(dy) <= 2 * abs(dr)
    assert product * q <= 2 * scale * abs(dr)
    if not r:
        return 1
    return (1 + mixed(y, r, dy, dr, False, product * q, scale * 2)
            + mixed(x, r, dx, dr, True, product * q, scale * 2))


def integer_checks():
    paths = 0
    for x in range(1, 97):
        for y in range(1, 97):
            assert (x < y) == (x % y != 0 and (x % y) % x == 0)
            assert (x == y) == (x % y == y % x == 0)
            if x > y:
                paths += mixed(x, y)
    print(f"Compared 9216 pairs, checked {paths} mixed slope steps including terminal calls.")
    modulus = 1
    for k in range(1, 513):
        modulus = lcm(modulus, k + 2)
        a, b = modulus - 1, k + 2
        assert gcd(a, b) == 1
        for i in range(1, k + 1):
            b = a % b
            assert b == k + 2 - i
    print("Checked the lcm construction at all 512 lengths.")


def quadratic(trace):
    """Use A+Bz with z=(trace-sqrt(trace^2-4))/2. Compare by integer squaring."""
    delta = trace * trace - 4

    def mul(u, v):
        a, b = u
        c, d = v
        return a * c - b * d, a * d + b * c + trace * b * d

    def positive(u):
        a, b = u
        # 2(A + Bz) = r - B sqrt(delta).
        r = 2 * a + trace * b
        if b >= 0:
            return r > 0 and r * r > b * b * delta
        return r >= 0 or r * r < b * b * delta

    def step(u, q):
        a, b = u
        r = 1 - q * a, -q * b
        assert positive(r) and positive((a - r[0], b - r[1]))
        return r

    z, t = (0, 1), trace
    for _ in range(8):
        actual = step(step(z, t - 1), t + 1)
        assert actual == mul(mul(z, z), z)
        z, t = actual, t ** 3 - 3 * t
        assert mul(z, (t - z[0], -z[1])) == (1, 0)


def translate(graph):
    def index(i, n):
        return n + 1 - i if i < n else i - n
    return [(index(i, n), index(j, n)) for n, (i, j) in enumerate(graph)]


def chronological(scheme, a, b):
    values = [a, b]
    fresh = True
    for i, j in scheme:
        x, y = values[i], values[j]
        z = x % y if y else x
        fresh &= x > y > z > 0 and z not in values
        values.append(z)
    return fresh, values[-1]


def weighted(n):
    lower = 2 ** (n - 1)
    witness = {(a, b): shortest(a, b)
               for a in range(lower + 1, 2 * lower)
               for b in range(lower, a) if gcd(a, b) == 1}
    schemes = dict.fromkeys(witness.values())
    weights = [{p: weight(*p) for p in witness} for weight in (
        lambda a, b: 1, lambda a, b: (a - b) ** 2,
        lambda a, b: int(b % 5 == 0), lambda a, b: int(b == lower and a == lower + 1))]
    totals = [sum(w.values()) for w in weights]
    assert all(totals)
    peaks = [0] * len(weights)
    for g in schemes:
        s = translate(g)
        costs = [0] * len(weights)
        moments = [Fraction(0) for _ in weights]
        for p, best in witness.items():
            fresh, v = chronological(s, *p)
            assert (fresh and v == 1) == evaluate(g, *p)
            if not v:
                continue
            optimal = fresh and v == 1 and len(best) == len(g)
            for i, w in enumerate(weights):
                if optimal:
                    costs[i] += w[p]
                moments[i] += Fraction(w[p] * p[0], v)
        for i in range(len(weights)):
            assert lower * costs[i] <= moments[i]
            peaks[i] = max(peaks[i], costs[i])
    for mass, total in zip(peaks, totals):
        assert mass * len(schemes) >= total
    print(f"{n} bits, {len(witness)} pairs and {len(schemes)} distinct witnesses, "
          f"maximum optimal hit masses {peaks} out of {totals}.")


if __name__ == "__main__":
    integer_checks()
    for m in range(3, 35):
        quadratic(m)
    print("Checked 512 real Pierce steps for 32 quadratic units with exact signs.")
    for width in range(4, 8):
        weighted(width)

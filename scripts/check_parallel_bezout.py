#!/usr/bin/env python3
"""Finite tests of the table, descent, signed certificates and bit layout.

The exhaustive evaluations use small moduli and tables. The large-parameter
test works symbolically with bit counts. It does not allocate the full table.
"""
from collections import Counter
from itertools import product
from math import comb, gcd, isqrt, prod


def ell(m):
    return max(1, m.bit_length())


def form(x, u):
    return sum(a*b for a, b in zip(x, u, strict=True))


def encode(values, width):
    assert all(0 <= x < 1 << width for x in values)
    wire = sum(v << (j*width) for j, v in enumerate(values))
    assert tuple((wire >> (j*width)) % (1 << width) for j in range(len(values))) == values
    return wire


def check_parameters():
    # The first case where the large-parameter construction applies.
    n = 1 << 64
    k = (ell(n)-1) // 8
    r, top = k // ell(k), 1 << (2*k)
    count = top // (16*k)
    pool = []
    for p in range(2*count, top+1):
        if all(p % u for u in range(2, isqrt(p)+1)):
            pool.append(p)
            if len(pool) == count:
                break
    assert 1 << k <= count == len(pool)
    t = prod(pool)
    d, cost, tail = k*r, top**4, top**2+1
    assert 2*top**r <= cost*comb(count, r) and cost <= 2*n
    assert (2*t).bit_length() <= tail and t.bit_length() <= n
    turns = n//d + 1 + tail
    assert (turns+1)*ell(n)**2 <= 20480*n*ell(ell(n))
    print(f"At n = 2^64 the pool has {count} primes, product length {ell(t)}, gain {d}")


def cut(c, w, v):
    h, rem = divmod(c*v, w)
    f = gcd(c, h)
    q = c // f
    j, z = divmod(q*v, w)
    assert h == f*j and rem == f*z
    return z, q, j


def check_windows():
    windows = inside = 0
    for t in (2, 6, 30, 210):
        for b in range(2*t, 4*t+1):
            owner = set()
            for i in range(t):
                left = b*i//t
                for v in range(left+1, left+b//(2*t)+1):
                    assert 0 < v < b and t*v//b == i and v not in owner
                    owner.add(v)
                    z, q, j = cut(t, b, v)
                    assert z > 0 and gcd(t, i)*z < b
                    assert cut(t, 5*b, 5*(v+7*b)) == (5*z, q, j+7*q)
                    inside += 1
                windows += 1
    print(f"Disjoint scalar windows {windows}, interior points {inside}")


def check_density():
    # Enumerate the modular distribution by convolution, then count the
    # exact union-bound numerator using independent draws with replacement.
    checked = 0
    for n, m, t, d, cost in ((3, 2, 2, 1, 2), (4, 2, 6, 1, 2), (3, 3, 2, 1, 2)):
        s = 3
        span = 1 << (n + ell(m) + 1)
        size = span**m
        k = 8*cost*(n*(m+1)+s)
        assert t <= cost*sum(gcd(t, i) >= 1 << d for i in range(t))
        union = 0
        for b in range(2, 1 << n):
            assert 2*m*b <= span
            c, e = (t, d) if b >= 2*t else (1, 1)
            target = {v for v in range(b) if 0 < cut(c, b, v)[0] << e <= b}
            assert 4*cost*len(target) >= b
            for y in product(range(1 << n), repeat=m):
                if gcd(b, *y) != 1:
                    continue
                dist = Counter({0: 1})
                for z in y:
                    part = Counter(z*r % b for r in range(span))
                    new = Counter()
                    for i, ni in dist.items():
                        for j, nj in part.items():
                            new[(i+j) % b] += ni*nj
                    dist = new
                hits = sum(dist[v] for v in target)
                assert sum(dist.values()) == size
                assert b*hits >= (span-b)**m * len(target)
                assert 8*cost*hits >= size
                union += (size-hits)**k
                checked += 1
        assert (union << s) <= size**k
    print(f"Primitive modular tests {checked}, three exact table failure bounds")


def compute(x, n, t, rounds, table):
    """Evaluate even adversarial tables. Use gcd only for independent checks
    and the cancellation factors, which are also checked via prime products.
    """
    m = len(x)
    width = n+ell(m)+1
    order = x + tuple(a for row in table for a in row)
    encode(x, n)
    encode(order, width)
    assert all(len(r) == m for r in table)
    pivot = next((i for i, a in enumerate(x) if a), None)
    a = w = 0 if pivot is None else x[pivot]
    u = (0,)*m
    true = gcd(*x)
    changes = 0
    for _ in range(rounds):
        if w == 0:
            assert true == 0 and not any(x)
            continue
        best = (w, u)
        for v in table:
            value = form(x, v)
            for c in (1, t):
                z, q, j = cut(c, w, value)
                assert q*prod(p for p in (2, 3, 5) if c % p == 0 and c*value//w % p == 0) == c
                row = tuple((q*h + (a-(j*g % a))) % a for h, g in zip(v, u, strict=True))
                assert z % true == 0 and (form(x, row)-z) % a == 0
                if 0 < z < best[0]:
                    best = z, row
        changes += best[0] < w
        w, u = best
        assert 0 < w <= a and all(0 <= h < a for h in u)
    correction = (a+form(x, u)-w)//a if a else 0
    assert a+form(x, u) == w+a*correction
    weights = tuple(h + (1-correction if i == pivot else 0) for i, h in enumerate(u))
    ok = int(all((h % w if w else h) == 0 for h in x))
    assert (w == true) == bool(ok)
    assert form(x, weights) == w
    assert all(abs(h) <= 1+m*(1 << n) for h in weights)
    plus = tuple(max(h, 0) for h in weights)
    minus = tuple(max(-h, 0) for h in weights)
    encode((w, *plus, ok, *minus), width)
    return ok, w, weights, changes


def check_reports():
    # One small table reused across all inputs and all rounds. Also try
    # the empty table and an all-zero table on every input.
    cases = failures = longest = 0
    for m, n in ((0, 1), (1, 5), (2, 4), (3, 3), (4, 2)):
        rows = tuple(product(range(2), repeat=m))
        for x in product(range(1 << n), repeat=m):
            for table in (rows, (), ((0,)*m,)):
                ok, _, _, steps = compute(x, n, 2, n+3, table)
                if table == rows:
                    assert ok
                cases += 1
                failures += 1-ok
                longest = max(longest, steps)
    print(f"Reports {cases}, detected failures {failures}, most strict decreases {longest}")
    x = (77, 110, 154, 70)
    ok, w, coeffs, steps = compute(x, 8, 30, 1, ((0, 1, 0, 1),))
    assert (ok, w, coeffs, steps) == (1, 1, (-7, 3, 0, 3), 1)
    print(f"Worked example {x} gives {w} with coefficients {coeffs}")


if __name__ == "__main__":
    check_parameters()
    check_windows()
    check_density()
    check_reports()

#!/usr/bin/env python3
"""Exact finite tests for Threshold circuits, integer division and short remainder derivations.

The packed gates use a small modulus and a directly checked radix. The other
tests exercise the identities independently, without the very large constants
in the machine cost bound. All ranges are finite and deterministic.
"""
from itertools import product
from math import gcd, isqrt, prod


def power(poly, e, modulus):
    """Raise a coefficient vector to a power, reducing after each product."""
    ans = [1]
    for _ in range(e):
        new = [0] * (len(ans) + len(poly) - 1)
        for i, u in enumerate(ans):
            for j, v in enumerate(poly):
                new[i + j] += u * v
        ans = [z % modulus for z in new]
    return ans


def flip(poly, pe):
    new = [z * (pe - 1) for z in poly]
    new[0] += 1
    return new


def eval_poly(poly, x):
    result = 0
    for v in reversed(poly):
        result = x * result + v
    return result


def constants(primes, e, span, weights):
    """Construct the shifted indicators over Z/SZ, then lift every coefficient."""
    t = prod(primes)
    s = t ** e
    assert len(primes) * span < 2 ** e
    assert sum(max(weights[p]) for p in primes) < span
    g = [0] * ((max(primes) - 1) * e ** 2 + 1)
    for p in primes:
        pe = p ** e
        for r, w in enumerate(weights[p]):
            assert 0 <= r < p and w >= 0
            f = power([p - r, 1], p - 1, s)
            for _ in range(2):
                f = power(flip(f, pe), e, s)
            scale = (t // p) ** e * (pe * w // span + 1)
            for i, z in enumerate(flip(f, pe)):
                g[i] = (g[i] + scale * z) % s
    d = eval_poly(g, span) + span + 1
    return d, eval_poly(g, d), s, span


def gate(word, x):
    d, data, s, span = word
    assert 0 <= x <= span < d
    # The two remainder operations are expanded into ordinary arithmetic.
    z = d - x
    k = data // z
    h = k * z
    f = data - h
    j = f // s
    b = j * s
    y = f - b
    v = span * y
    out = v // s
    assert 0 <= h <= data and 0 <= b <= f and 0 <= y < s
    return out


def packed_updates():
    primes, e, span = (2, 3), 8, 64
    t = prod(primes)
    assert t == 6
    states = list(range(span + 1))
    seen = 0
    for turn in range(6):
        def send(p, q, r):
            return (turn + 1) * (r + 1) ** 2 + p * (r + q) + turn * q + 1

        def weight(p, r):
            return (3 * send(p, 2, r) + 4 * send(p, 3, r)) % 6

        weights = {p: [weight(p, r) for r in range(p)] for p in primes}
        word = constants(primes, e, span, weights)
        for x in range(span + 1):
            y = gate(word, x)
            assert y == sum(weights[p][x % p] for p in primes)
            for q in primes:
                assert y % q == sum(send(p, q, x % p) for p in primes) % q
            seen += 1
        states = [gate(word, x) for x in states]
        assert all(0 <= x < span for x in states)
    print(f"Packed table evaluations {seen}, six layers on {len(states)} inputs")


def carry_counts(combined, base):
    """Compare all delayed carries with the ordinary recurrence."""
    counts = []
    carry = 0
    for j, r in enumerate(combined):
        flags = [combined[i] >= base and
                 all(z + 1 >= base for z in combined[i+1:j])
                 for i in range(j)]
        count = sum(flags)
        assert int(count > 0) == carry
        counts.append(count)
        carry = (r + carry) // base
        assert carry <= 1
    return counts


def sources(length):
    """Pick distinct primes strictly above the capacity used by the grid."""
    p = 64 * (length + 3) ** 2
    primes = []
    while len(primes) < length + 2:
        p += 1
        if all(p % q for q in range(2, isqrt(p) + 1)):
            primes.append(p)
    return primes


def binary_inputs():
    tested = nonzero = 0
    for n in range(13):
        primes = sources(n)
        m, t = len(primes), prod(primes)
        b = (n + 3).bit_length()
        base, size = 1 << b, 1 << n
        cap = 64 * (n + 3) ** 2
        crt = [(t // p) * pow(t // p, -1, p) for p in primes]
        for x in range(size):
            pieces = [(x % p) * a % t for p, a in zip(primes, crt)]
            estimate = sum(4 * m * y // t for y in pieces)
            k = (estimate + m) // (4 * m)
            assert sum(pieces) == x + k * t and k <= m
            nonzero += k > 0
            pieces.append(t * (m - k) + size - (t * m) % size)
            cols = [sum((y >> (b*j)) % base for y in pieces) for j in range(n)]
            assert all(c < base ** 2 for c in cols)
            combined = [c % base + (cols[j-1] // base if j else 0)
                        for j, c in enumerate(cols)]
            counts = carry_counts(combined, base)
            out = 0
            for i in range(n):
                j, pos = divmod(i, b)
                signal = combined[j] * (n+1) + counts[j]
                assert max(estimate, signal) < cap < min(primes)
                digit, incoming = divmod(signal, n+1)
                digit = (digit + int(incoming > 0)) % base
                out += ((digit >> pos) & 1) << i
            assert out == x
            tested += 1
    chains = 0
    for v in product(range(7), repeat=5):
        carry_counts(v, 4)
        chains += 1
    print(f"Binary conversions {tested}, nonzero corrections k {nonzero}")
    print(f"Exhaustive base-four carry tests on five columns {chains}")


def answer(m, x):
    limit = 1 << m
    size = limit * limit
    a, b, p, q, t, u = size, x, 1, 0, 0, 1
    turns = 0
    while b > limit:
        assert a*u + b*t == size and a*q + b*p == x
        assert abs(u*p - t*q) == 1
        assert max(a, b, p, q, t, u) <= size
        r, s = divmod(a, b)
        a, b, p, q, t, u = b, s, q, p + r*q, u, t + r*u
        turns += 1
    assert turns <= 4*m
    assert 0 <= q <= u <= limit and u > 0
    assert abs(u*x - q*size) == b <= limit
    return q, u, turns


def slopes():
    checked = longest = transfers = 0
    for m in range(9):
        for x in range(1 << (2*m)):
            _, _, k = answer(m, x)
            longest = max(k, longest)
            checked += 1
    for m in range(1, 7):
        for w in range(2, 193):
            for v in range(1, w):
                g = gcd(v, w)
                if w // g <= 1 << m:
                    continue
                x = ((1 << (2*m)) * v) // w
                p, q, _ = answer(m, x)
                z = abs(q*v-p*w)
                assert z > 0 and z % g == 0 and (z << (m-1)) <= w
                transfers += 1
    print(f"Dyadic inputs {checked}, maximum Euclidean updates {longest}")
    print(f"Positive lifted multiples {transfers}")


def residue_product():
    """Compute a product through logarithm tables and a binary correction."""
    primes = (2, 3, 5, 7, 11, 13, 17)
    t, r = prod(primes), len(primes)
    bits = 15
    assert 4 << bits <= t
    data = []
    for p in primes:
        g = next(h for h in range(1, p)
                 if len({pow(h, a, p) for a in range(p-1)}) == p-1)
        log = {pow(g, a, p): a for a in range(p-1)}
        log[0] = 0
        data.append((p, g, log, (t // p) * pow(t // p, -1, p)))
    tested = zeros = 0
    for n in range(6):
        for factors in product(range(8), repeat=n):
            pieces = []
            for p, g, log, z in data:
                digits = [x % p for x in factors]
                residue = 0 if 0 in digits else pow(g, sum(log[x] for x in digits), p)
                assert residue == prod(factors) % p
                pieces.append(residue * z % t)
            estimate = sum((4*r*y) // t for y in pieces)
            k = (estimate + r) // (4*r)
            result = (sum(pieces) + (r-k)*t - (r*t) % (1 << bits)) % (1 << bits)
            assert result == prod(factors)
            tested += 1
            zeros += result == 0
    print(f"Products by residue logarithms {tested}, zero products {zeros}")


def reciprocal():
    """Evaluate all candidate shifts, including the case of no successful test."""
    tested = endpoints = 0
    for m in range(9):
        for y in range(1 << m):
            trials = []
            for i in range(m):
                d = 1 << (i+1)
                u = max(d-y, 0)
                value = sum(d**j * u**(m-1-j) for j in range(m))
                active = d // 2 <= y < d
                if active:
                    assert y*value == d**m - u**m
                trials.append((active, value, m*(i+1)))
            for x in range(1 << m):
                q = sum(active * (((x+1)*v) >> shift) for active, v, shift in trials)
                assert q == (x // y if y else 0)
                assert x - y*q == (x % y if y else x)
                if y and x+1 == 1 << m and y & (y-1) == 0:
                    assert next((x+1)*v*y == x << shift
                                for active, v, shift in trials if active)
                    endpoints += 1
                tested += 1
    print(f"Shifted reciprocal divisions {tested}, exact lower endpoints {endpoints}")


if __name__ == "__main__":
    packed_updates()
    binary_inputs()
    slopes()
    residue_product()
    reciprocal()

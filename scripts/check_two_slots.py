#!/usr/bin/env python3
"""Direct state search, path recurrence, affine classes and both reload constructions."""
from collections import deque
from functools import cache
from itertools import combinations
from math import gcd


def literal(a, b, reloads, allowed=None):
    """All live sets of size at most two. Deletion and an allowed read cost zero."""
    start = frozenset((a, b))
    allowed = start if allowed is None else allowed
    costs = {(start, reloads): 0}
    queue = deque([(start, reloads)])
    result = {}

    def add(state, cost, free):
        if cost < costs.get(state, cost + 1):
            costs[state] = cost
            (queue.appendleft if free else queue.append)(state)

    while queue:
        live, left = queue.popleft()
        k = costs[live, left]
        for x in live:
            if x:
                result[x] = min(result.get(x, k), k)
            add((live - {x}, left), k, True)
        calls = {x % y for x in live for y in live if y}
        for free, values in ((False, calls), (True, allowed if left else ())):
            for x in values:
                available = live | {x}
                n = min(2, len(available))
                # All smaller sets follow by free deletion.
                for kept in combinations(available, n):
                    state = (frozenset(kept), left - int(free and left == 1))
                    add(state, k + int(not free), free)
    return result


def paths(a, b, reloads, allowed=None):
    """Search only strictly decreasing positive paths. A budget of two means unlimited."""
    allowed = {a, b} if allowed is None else allowed

    @cache
    def visit(x, y, left):
        r = x % y
        answers = {y: 0}
        if r:
            for u in {x, y} | allowed:
                if u in (x, y):
                    remain = left
                elif left:
                    remain = left - int(left == 1)
                else:
                    continue
                for z, k in visit(u, r, remain):
                    answers[z] = min(answers.get(z, k + 1), k + 1)
        return tuple(answers.items())

    return {a: 0, **dict(visit(a, b, reloads))}


def audit_small():
    pairs = comparisons = savings = protected = 0
    first = None
    for a in range(2, 49):
        for b in range(1, a):
            pairs += 1
            counts = []
            for reloads in range(3):
                actual = literal(a, b, reloads)
                assert actual == paths(a, b, reloads), (a, b, reloads)
                counts.append(actual[gcd(a, b)])
                comparisons += len(actual)
            for allowed in ({a}, {b}):
                left = literal(a, b, 2, allowed)
                assert left == paths(a, b, 2, allowed), (a, b, allowed)
                assert counts[0] >= left[gcd(a, b)] >= counts[2]
                protected += len(left)
            assert counts[0] >= counts[1] >= counts[2]
            if counts[0] > counts[1]:
                savings += 1
                first = first or (a, b, *counts)
    print(f"Direct search and path recurrence agree on {pairs} pairs, three reload budgets, "
          f"{comparisons} positive targets including inputs.")
    print(f"With only one input protected, both choices agree on {protected} positive targets.")
    print(f"One reload improves {savings} gcd costs. First (a,b,costs) = {first}.")


def slopes(a, depth):
    """Compute every nonempty positive quotient class up to the indicated depth."""
    left, right = (1, 0), (0, 1)

    def value(X, b):
        return a * X[0] + b * X[1]

    # Each state specifies the last two forms and all b following this history.
    work = [(left, right, tuple(range(1, a)), depth)]
    nodes = classes = total = resets = 0
    while work:
        X, Y, domain, k = work.pop()
        nodes += 1
        d, e = X[1], Y[1]
        assert e and abs(d) <= 2 * abs(e)
        groups = {}
        for b in domain:
            x, y = value(X, b), value(Y, b)
            assert 0 < y <= b < a and y < x <= a
            if d * e > 0:
                assert abs(d) <= abs(e) and (2 * y <= x or 2 * abs(d) <= abs(e))
            q, r = divmod(x, y)
            if r:
                groups.setdefault(q, []).append(b)
        if not groups:
            continue
        H = max(value(Y, b) for b in domain)
        m = min(groups)
        for q, indices in groups.items():
            Z = X[0] - q * Y[0], d - q * e
            classes += 1
            total += len(indices)
            assert q * abs(e) <= 2 * abs(Z[1]) and abs(Z[1]) <= 3 * q * abs(e)
            assert e * Z[1] < 0 and Z[1] != 1
            for b in indices:
                y, z = value(Y, b), value(Z, b)
                assert 0 < z < y and z == value(X, b) % y
                assert q * y <= 4 * m * H
            if k > 1:
                for partner in {left, right, X, Y}:
                    resets += int(partner not in (X, Y))
                    work.append((partner, Z, indices, k - 1))
    return nodes, classes, total, resets


def tail(n):
    e, o = 2, 3
    for _ in range(n):
        e += 2 * o
        o += 3 * e
    return e, o


def solo(a, b):
    """Minimum calls for one without reloads. None means no path."""
    @cache
    def visit(x, y):
        if y == 1:
            return 0
        if gcd(x, y) > 1:
            return None
        r = x % y
        choices = (visit(y, r), visit(x, r))
        return 1 + min(t for t in choices if t is not None)

    return visit(a, b)


def digits(a, b):
    result = []
    while b:
        q, r = divmod(a, b)
        a, b = b, r
        result.append(q)
    return result


def ternary(m):
    """The instructions themselves use just the displayed two positive values."""
    x, b = tail(m)[0], tail(m - 1)[1]
    assert gcd(x, b) == 1 and max(digits(x, b)) <= 3
    assert solo(x, b) == 2 * m
    y = x % b
    p, d, calls = m, 1, 1
    while p > 1:
        if p % 3:
            x, y = y, y % (x % y)
            p -= 1
        else:
            y = x % (x % y)
            p //= 3
            d *= 3
        calls += 2
        assert (x, y) == (tail(p * d)[0], tail((p - 1) * d)[0])
    assert y == 2 and b % y == 1
    h = 0
    while 3 ** (h + 1) <= m:
        h += 1
    assert calls + 1 <= 6 * h + 4
    if 3 ** h == m:
        assert calls + 1 == 2 * h + 2
    return calls + 1


def check_gap(b, r, c, n):
    a = b + c
    assert a.bit_length() == b.bit_length()
    assert gcd(a, b) == 1 and b > c > r > 2
    assert a % b == c and b % c == r and a % c == r
    assert b % r == 2 and a % 2 == 1
    assert a % 19 == r % 19 == 0
    assert solo(a, b) == 2 * n + 3
    values = {a, b}
    for i in range(1, 5):
        values |= {x % y for x in values for y in values if y}
        assert (1 in values) == (i == 4)


def gaps():
    r, c = tail(5)
    b = 2332393034
    assert b + c == 2332496981
    check_gap(b, r, c, 5)
    print(f"32-bit example ({b + c},{b}) needs 13 calls without reloads. "
          f"The four-call path gives {c}, {r}, 2, 1.")
    samples = 0
    widths = [72, 73, 180, 239, 240, 241, 479, 480, 719, 720, 960, 1536, 2048]
    for M in widths:
        n = 20 * (M // 240) + 5
        L = 2 * n + 3
        assert M <= 6 * L + 161
        r, c = tail(n)
        assert (r % 19, c % 19) == (0, 17)
        P = c * r
        z = r + c * (2 * pow(c, -1, r) % r)
        start = z + ((1 << M) // P + 1) * P
        length = 1 << (M // 2 - 36)
        for i in sorted({0, length // 3, length // 2, length - 1}):
            b = start + i * P
            assert b.bit_length() == M + 1
            check_gap(b, r, c, n)
            samples += 1
    print(f"Verified {samples} progression members in {len(widths)} widths through 2049 bits.")


def main():
    audit_small()
    stats = [slopes(a, 6) for a in (37, 128, 251, 512, 997)]
    nodes, classes, total, resets = [sum(col) for col in zip(*stats)]
    print(f"Through six calls on five grids, {nodes} nodes, {classes} positive classes, "
          f"{total} continuations, {resets} reload branches.")
    assert solo(11992, 6507) == 12
    costs = [ternary(m) for m in range(1, 244)]
    print(f"Bounded-quotient descent checked at all 243 indices. "
          f"At index 243 the two costs are 486 and at most {costs[-1]}.")
    gaps()


if __name__ == "__main__":
    main()

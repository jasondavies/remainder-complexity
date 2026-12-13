#!/usr/bin/env python3
"""Exact tests of first crossings, divisor hits and the six-move compiler.

All endpoints are rational. A collapsed interval may contain one point,
so the two inclusion flags are kept even for zero Lebesgue measure.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import gcd


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q
    left: bool = True
    right: bool = True

    def __bool__(self):
        return self.lo < self.hi or (self.lo == self.hi and self.left and self.right)

    def contains(self, x):
        return (x > self.lo or (self.left and x == self.lo)) and (
            x < self.hi or (self.right and x == self.hi))

    def cut(self, form, strict):
        """Intersect with u + v t > 0 (strict) or u + v t >= 0."""
        u, v = form
        if not v:
            return self if u > 0 or (u == 0 and not strict) else EMPTY
        root = Q(-u, v)
        if v > 0:
            if root < self.lo:
                return self
            keep = not strict and (self.left or root != self.lo)
            return Interval(root, self.hi, keep, self.right)
        if root > self.hi:
            return self
        keep = not strict and (self.right or root != self.hi)
        return Interval(self.lo, root, self.left, keep)

    def overlap(self, other):
        return max(0, min(self.hi, other.hi) - max(self.lo, other.lo))


EMPTY = Interval(Q(0), Q(0), False, False)
UNIT = Interval(Q(0), Q(1), False, False)
J = (Interval(Q(4, 11), Q(3, 7)), Interval(Q(4, 7), Q(3, 4)))
COST = dict(A=1, B=1, C=2, D=2, E=3, F=3)


def sub(x, q, y):
    return x[0] - q * y[0], x[1] - q * y[1]


def crossings(graph, limit, qs=(), forms=((1, 0), (0, 1)), cell=UNIT):
    """Partition the first-crossing event by the preceding history.

    The residual limit is floor(X / product(1+q_i)). A first crossing
    occurs exactly when the next quotient is at least this limit.
    """
    if len(qs) == len(graph):
        return
    i, j = graph[len(qs)]
    x, y = forms[i], forms[j]
    positive = cell.cut(y, True)
    if not positive:
        return
    cross = positive.cut(sub(x, limit, y), False)
    if cross:
        yield qs, cross
    for q in range(limit):
        r = sub(x, q, y)
        branch = positive.cut(r, False).cut(sub(y, 1, r), True)
        if branch:
            yield from crossings(graph, limit // (q + 1), qs + (q,), forms + (r,), branch)


@cache
def tuples(k, limit):
    if k == 0:
        return 1
    result = sum(tuples(k - 1, limit // j) for j in range(1, limit + 1))
    # A rational lower bound for the right side of the Rankin estimate.
    # e >= 5/2 and log X >= floor(log2 X) * log 2 >= floor(log2 X) * 2/3.
    a = Q(2 * (limit.bit_length() - 1), 3)
    assert result <= limit * (Q(5, 2) * (1 + a / k)) ** k
    return result


def run(graph, p, b):
    regs, qs = [p, b], []
    for i, j in graph:
        if not regs[j]:
            break
        q, r = divmod(regs[i], regs[j])
        qs.append(q)
        regs.append(r)
    return qs, regs[2:]


@cache
def grid(p):
    return [(b, Q(b, p)) for b in range(2, p)]


def verify_transfer(graph, limit, denominators, intervals, stats):
    cells = dict(crossings(graph, limit))
    ordered = sorted(cells.values(), key=lambda s: (s.lo, s.hi))
    for a, b in zip(ordered, ordered[1:]):
        assert a.hi < b.lo or (a.hi == b.lo and not (a.right and b.left))
    k = len(graph)
    n = k * tuples(k, limit)
    assert len(cells) <= n
    stats["crossing cells"] += len(cells)
    stats["singleton cells"] += sum(s.lo == s.hi for s in ordered)
    volume = sum(cell.overlap(iv) for cell in ordered for iv in intervals)
    for p in denominators:
        # Count the whole crossing event even for schemes that never hit.
        targets = {r for r in range(1, p) if p % r == 0}
        small, hits, crossed = set(), 0, 0
        for b, t in grid(p):
            if not any(iv.contains(t) for iv in intervals):
                continue
            stats["graph and input pairs"] += 1
            qs, rs = run(graph, p, b)
            first, seen = None, False
            forms = [(1, 0), (0, 1)]
            weight = 1
            for step, (q, r) in enumerate(zip(qs, rs, strict=True)):
                i, j = graph[step]
                u, v = sub(forms[i], q, forms[j])
                forms.append((u, v))
                weight *= q + 1
                assert u * p + v * b == r and abs(v) <= weight
                if weight > limit and first is None:
                    first = tuple(qs[:step])
                if r in targets and not seen:
                    seen, hits = True, hits + 1
                    if first is None:
                        key = (tuple(qs[:step + 1]), r)
                        assert v and key not in small
                        small.add(key)
                    if len(qs) < k:
                        stats["hits before undefined calls"] += 1
            on_grid = [key for key, iv in cells.items() if iv.contains(t)]
            assert on_grid == ([] if first is None else [first])
            crossed += first is not None
        assert len(small) <= len(targets) * n
        assert crossed <= p * volume + len(intervals) * n
        assert hits <= len(small) + crossed
        assert hits <= p * volume + (len(intervals) + len(targets)) * n
        stats["small product hits"] += len(small)
        stats["large product hits"] += hits - len(small)
        stats["transfer bounds"] += 1


def words(k):
    if k == 0:
        yield ""
    for move, cost in COST.items():
        if cost <= k:
            for prefix in words(k - cost):
                yield prefix + move


def compile_word(word):
    """Register indices 0, 1 are the original inputs. The last one is h."""
    graph = []
    for m in word:
        h = len(graph) + 1
        first = 0 if m in "ACE" else 1
        graph.append((first, h))
        if m in "CD":
            graph.append((h, h + 1))
        if m in "EF":
            graph.extend([(1 - first, h), (h + 2, h + 1)])
    return tuple(graph)


def direct(word, p, b):
    """Yield every defined output, including intermediate results."""
    h = b
    for m in word:
        if not h:
            return
        u, v = p % h, b % h
        if m in "AB":
            h = u if m == "A" else v
        elif m in "CD":
            r = u if m == "C" else v
            yield r
            if not r:
                return
            h %= r
        else:
            x, y = (v, u) if m == "E" else (u, v)
            yield y
            yield x
            if not y:
                return
            h = x % y
        yield h


def six_moves(stats):
    grids = (97, 120, 503, 840, 1009)
    instances = [(p, b) for p in grids for b, t in grid(p) if any(iv.contains(t) for iv in J)]
    found = set()
    print("For each budget, the counts give gcd hits / grid points in J.")
    for k in range(1, 7):
        group = list(words(k))
        assert len(set(group)) == len(group) <= 3 ** k
        for word in group:
            graph = compile_word(word)
            assert len(graph) == k
            if k <= 4:
                verify_transfer(graph, 7, (29, 48, 105), J, stats)
            for p, b in instances:
                g = gcd(p, b)
                assert g < b
                _, rs = run(graph, p, b)
                assert list(direct(word, p, b)) == rs
                stats["expanded word runs"] += 1
                assert all(r % g == 0 for r in rs)
                if g in rs:
                    found.add((p, b))
                    if g != rs[-1]:
                        stats["gcd hits lost by final-only tests"] += 1
        report = []
        for p in grids:
            bs = [b for a, b in instances if a == p]
            if p >= 100:
                assert len(bs) * 5 >= p
            report.append(f"{p} {sum((p, b) in found for b in bs)}/{len(bs)}")
        print(f"k={k}  words of cost k={len(group)}  " + "  ".join(report))


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for verification.")
    stats = Counter()
    # Include every ordered graph with three calls, including copies,
    # zeros and division by zero. End execution at the first undefined call.
    for graph in product(*(tuple(product(range(n), repeat=2)) for n in (2, 3, 4))):
        stats["unrestricted graphs"] += 1
        verify_transfer(graph, 1, (7, 12), (UNIT,), stats)
        verify_transfer(graph, 6, (11, 30, 37), (UNIT,), stats)
        verify_transfer(graph, 12, (23, 60, 101), J, stats)
    # At b/p = 3/11 the two different forms at indices 3 and 4 agree.
    # Both orderings of that division have quotient one only at equality.
    graph = ((0, 1), (0, 2), (1, 2), (4, 3), (3, 4), (0, 4))
    key = (3, 5, 1, 1, 1)
    assert dict(crossings(graph, 192))[key] == Interval(Q(3, 11), Q(3, 11))
    verify_transfer(graph, 192, (11, 22, 111), (UNIT,), stats)
    assert stats["singleton cells"] > 0
    six_moves(stats)
    assert stats["unrestricted graphs"] == 576
    assert stats["hits before undefined calls"] and stats["gcd hits lost by final-only tests"]
    assert stats["small product hits"] and stats["large product hits"]
    for label in sorted(stats):
        print(f"{label} = {stats[label]}")


if __name__ == "__main__":
    main()

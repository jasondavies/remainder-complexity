#!/usr/bin/env python3
"""Finite checks for the two randomized search strategies and the lower bounds.

The same finite set of terms is evaluated with both kinds of observations.
Reference evaluation uses the symmetric operation directly. The strategy
below records calls, sorts the early terms and orients the last layer.
"""
from itertools import combinations
from math import comb, gcd


def terms(h):
    """Enumerate the distinct internal subterms by their two children."""
    children = [None, None]
    cones = [set(), set()]
    layers = [[0, 1]]
    for height in range(1, h + 1):
        layer = []
        for i, j in combinations(range(len(children)), 2):
            inside = cones[i] | cones[j]
            if len(inside) == height - 1:
                idx = len(children)
                children.append((i, j))
                cones.append(inside | {idx})
                layer.append(idx)
        layers.append(layer)
    return layers, children


def reference(a, b, children):
    values = [a, b]
    for i, j in children[2:]:
        x, y = values[i], values[j]
        values.append(max(x, y) % min(x, y) if x and y else 0)
    return values


class Calls:
    """Count the actual remainder operations, including those for comparisons."""
    def __init__(self, zero_only):
        self.zero_only = zero_only
        self.cost = 0

    def rem(self, x, y):
        assert y > 0
        self.cost += 1
        return x % y

    def less(self, x, y):
        if not self.zero_only:
            return x < y
        if x == 0 or y == 0:
            return x == 0 and y != 0
        r = self.rem(x, y)
        return r != 0 and self.rem(r, x) == 0

    def oriented(self, x, y):
        """Arguments are known to be in nonincreasing order."""
        assert x >= y
        return self.rem(x, y) if y else y

    def order(self, indices, values):
        if len(indices) < 2:
            return indices
        k = len(indices) // 2
        left = self.order(indices[:k], values)
        right = self.order(indices[k:], values)
        result = []
        while left and right:
            if self.less(values[right[0]], values[left[0]]):
                result.append(right.pop(0))
            else:
                result.append(left.pop(0))
        return result + left + right

    def checked(self, a, b, group):
        best = b
        for y in group:
            if y == 0:
                continue
            if self.zero_only:
                if not self.rem(best, y):
                    best = y
            elif self.less(y, best):
                best = y
        if self.rem(a, best) or self.rem(b, best):
            return None
        return best

    def fallback(self, a, b):
        while b:
            a, b = b, self.rem(a, b)
        return a


def run(a, b, layers, children, blocks, zero_only, hard):
    counter = Calls(zero_only)
    early = layers[-1][0]
    n = layers[-2][0]
    values = [a, b]
    for i, j in children[2:early]:
        x, y = values[i], values[j]
        if counter.less(x, y):
            x, y = y, x
        values.append(counter.oriented(x, y))
    order = counter.order(list(range(n)), values)
    rank = {i: pos for pos, i in enumerate(order)}
    winner = counter.checked(a, b, values)
    if winner:
        return winner, counter.cost
    for block in blocks:
        group = []
        for address in block:
            i, j = children[address]
            if j >= n:
                # Its cone already includes the other operand.
                assert i < n
                large, small = i, j
            elif rank[i] < rank[j]:
                large, small = j, i
            else:
                large, small = i, j
            group.append(counter.oriented(values[large], values[small]))
        winner = counter.checked(a, b, group)
        if winner:
            return winner, counter.cost
    return (b if hard else counter.fallback(a, b)), counter.cost


def check_runs(h, bound):
    layers, children = terms(h)
    last = layers[-1]
    size = len(last)
    assert size == {2: 2, 3: 6, 4: 25}[h]
    n = layers[-2][0]
    prev = last[0] - 2
    depth = (n - 1).bit_length()
    blocks = [last[i:i+h] for i in range(0, size, h)]
    pairs = [(a, b) for a in range(2, bound + 1) for b in range(1, a)]
    costs = [0, 0]
    promised = exact = trials = 0
    for a, b in pairs:
        expected = reference(a, b, children)
        target = gcd(a, b)
        eligible = target in expected
        promised += eligible
        exact += eligible and target not in expected[:last[0]]
        for w in (0, 1):
            rate = 1 + w
            setup = 3 * prev + 2 * depth * n + rate * (prev + 2) + 2
            fee = 2 * setup + rate * (size + h) + 2 * (size // h + 2)
            total = 0
            for batches in (blocks, blocks[::-1]):
                result, count = run(a, b, layers, children, batches, w, False)
                assert result == target
                total += count
            if eligible:
                assert total <= fee
                costs[w] = max(total, costs[w])
            if h > 3:
                continue
            for m in range(size + 1):
                hits = 0
                for sample in combinations(last, m):
                    result, count = run(a, b, layers, children, [sample], w, True)
                    trials += 1
                    hits += result == target
                    assert count <= setup + rate * m + 2
                    if target in expected[:last[0]] or any(expected[i] == target for i in sample):
                        assert result == target
                if eligible:
                    assert hits * size >= m * comb(size, m)
    print(f"h={h} A={bound} pairs={len(pairs)} promised={promised} "
          f"exact={exact} max forward+reverse={tuple(costs)} subset runs={trials}")


def check_charges():
    """Sum the forced active populations for every possible success count."""
    total = 0
    for h, size in ((2, 2), (3, 6), (4, 25), (5, 137)):
        for w in (0, 1):
            rate = w + 1
            d = h - 1
            for c in range(1, size + 1):
                deadline = d + rate * c - w
                mass = sum(size - max(0, (u - d) // rate) for u in range(deadline))
                assert mass == d * size + rate * sum(size - i for i in range(c)) - w * (size - c + 1)
                assert 2 * mass + 2 * w >= 2 * d * size + rate * (size + 1) * c
                assert 2 * size * mass >= c * (2 * d * size + rate * (size + 1) * size - 2 * w)
                total += 1
    print(f"Deadline and expectation inequalities verified for {total} nonempty success counts.")


def main():
    check_charges()
    check_runs(2, 96)
    check_runs(3, 64)
    check_runs(4, 192)


if __name__ == "__main__":
    main()

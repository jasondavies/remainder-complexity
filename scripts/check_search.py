#!/usr/bin/env python3
"""Cross-check the counts used in remainder-search and shared-subtrees.

No external dependencies.  The optional argument --levels N prints every
level through N, using O(N^2) integer operations and O(N) integers of space.
"""

from argparse import ArgumentParser
from itertools import combinations, product
from math import factorial


def levels(limit, k=2, kind="unordered"):
    """Postorder counts by the number of internal nodes.

    State j = H + 1 is the stack length.  Processing node i pushes t
    references followed by a k-ary reduction.  In each row the generating
    function for t has a linear denominator, so one running sum suffices.
    Omit states that cannot reach a one-element stack by the final row.
    """
    if k < 2 or kind not in {"unordered", "compact", "dfa", "relaxed"}:
        raise ValueError((k, kind))
    if kind == "unordered" and k != 2:
        raise ValueError("the unordered count is binary")
    m = k - 1
    prev = [1] + [0] * (m * limit + 1)
    for i in range(1, limit + 1):
        row = [0] * (len(prev) - m)
        total = 0
        for p, count in enumerate(prev):
            earlier = prev[p-k] if p >= k else 0
            if kind == "unordered":
                total = ((i+1) * total + count - (prev[p-1] if p else 0)
                         - 2 * (i-1) * earlier)
            elif kind == "dfa":
                total = i * total + 2 * count - i * earlier
            elif kind == "compact":
                total = i * total + count - (i-1) * earlier
            else:
                total = i * total + count
            if p > m:
                row[p-m] = total
        prev = row
        if kind == "unordered":
            quotient, residue = divmod(row[1], 2**i)
            assert residue == 0
            yield quotient
        else:
            yield row[1]


def enumerate_terms(limit):
    """Direct enumeration by joining unordered, distinct pairs of terms."""
    cones = {0: frozenset(), 1: frozenset()}
    layers = [[0, 1]]
    for h in range(1, limit+1):
        new = []
        for k in range(h):
            for j in range(k, h):
                if j == h-1 and h > 1:
                    # Every other operand belongs to the larger cone.
                    if k:
                        continue
                    pairs = ((a, b) for b in layers[j]
                             for a in (cones[b] | {0, 1}) if a != b)
                elif k + j < h-1 or (k and j and k + j < h):
                    # All non-input terms share the first binary term.
                    continue
                elif k == j:
                    pairs = combinations(layers[k], 2)
                else:
                    pairs = product(layers[k], layers[j])
                for a, b in pairs:
                    c = cones[a] | cones[b]
                    if len(c) == h-1:
                        index = len(cones)
                        cones[index] = c | {index}
                        new.append(index)
        layers.append(new)
        yield len(new)


def labeled_graphs(n, k, kind):
    """Small independent check by generating graphs in topological order.

    A preorder numbering from the root removes duplicate presentations.
    Address zero is the sink.  The DFA sink is rejecting with k self-loops.
    """
    colors = (0, 1) if kind == "dfa" else (0,)
    canonical = set()
    nodes = [(0, (0,) * k)]

    def visit():
        i = len(nodes)
        if i <= n:
            for dest in product(range(i), repeat=k):
                for flag in colors:
                    node = flag, dest
                    if kind != "relaxed" and node in nodes[1 if kind == "compact" else 0:]:
                        continue
                    nodes.append(node)
                    visit()
                    nodes.pop()
            return
        addresses = {0: 0}
        table = []

        def addr(j):
            if j not in addresses:
                addresses[j] = len(addresses)
                flag, dest = nodes[j]
                table.append((addresses[j], flag, tuple(addr(l) for l in dest)))
            return addresses[j]

        addr(n)
        if len(addresses) == n + 1:
            canonical.add(tuple(sorted(table)))

    visit()
    return len(canonical)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--levels", type=int, default=12, metavar="N")
    args = parser.parse_args()
    if args.levels < 1:
        parser.error("N must be positive")
    for kind in ("relaxed", "compact", "dfa"):
        for k, top in ((2, 4), (3, 3), (4, 2)):
            counts = list(levels(top, k, kind))
            assert counts == [labeled_graphs(n, k, kind) for n in range(1, top + 1)]
            print(kind, k, *counts)
    counts = list(levels(max(8, args.levels)))
    assert list(enumerate_terms(8)) == counts[:8]
    print("Direct enumeration agrees through level 8.")
    print("h  M(h)  W(h)  W(h)+M(h)")
    w = 0
    for h, count in enumerate(counts[:args.levels], 1):
        w += count
        assert (1 if h == 1 else h * counts[h-2]) <= count
        assert factorial(h) <= w <= 2 * count
        print(h, count, w, w+count)


if __name__ == "__main__":
    main()

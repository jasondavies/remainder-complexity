#!/usr/bin/env python3
"""Independent shortest paths for the register-hierarchy paper.

The graph computation, the abstract table, and actual integer remainder
computations use the same shortest-path solver. Each has its own operation.
Free reloads are zero-cost edges. A larger live set dominates all its subsets,
so voluntary deletions can wait until space is needed. Zero, duplicate and
identity results never help to reach a positive value.
"""
from collections import deque
from itertools import combinations
from math import gcd, inf, prod


if not __debug__:
    raise SystemExit("Checks require Python assertions.")


def shortest(inputs, goal, width, reloads, operation):
    """0-1 breadth-first search on sets of currently live values."""
    start = frozenset(inputs)
    assert len(start) == 2 and width >= 2
    dist = {start: 0}
    todo = deque([(start, 0)])
    while todo:
        store, cost = todo.popleft()
        if cost > dist[store]:
            continue
        if goal in store:
            return cost
        moves = [(v, 0) for v in start - store] if reloads else []
        for x, y in combinations(store, 2):
            v = operation(min(x, y), max(x, y))
            if v is not None and v not in store:
                moves.append((v, 1))
        for v, fee in moves:
            options = (store,) if len(store) < width else (store - {x} for x in store)
            for save in options:
                nxt = save | {v}
                value = cost + fee
                if value < dist.get(nxt, inf):
                    dist[nxt] = value
                    (todo.append if fee else todo.appendleft)((nxt, value))
    return inf


def node(i, j):
    assert i < j
    return j*j + i + 2


def slots(cone):
    order = sorted(cone | {0, 1})
    return {(i, j): order.index(node(u, v))
            for (i, u), (j, v) in combinations(enumerate(order), 2) if node(u, v) in cone}


def graphs(depth):
    level = {frozenset()}
    for _ in range(depth):
        extended = set()
        for seen in level:
            old = seen | {0, 1}
            for i, j in combinations(sorted(old), 2):
                w = node(i, j)
                if w in old:
                    continue
                grow = seen | {w}
                extended.add(grow)
                # A closed set is the cone of one term if all the other
                # operations are used by a larger one.
                used = set().union(*slots(grow))
                if all(q in used for q in range(2, len(grow) + 1)):
                    yield grow
        level = extended


def block_tree(h):
    chain = [0, 1]
    count = 2**h
    for _ in range(6*count - 2):
        chain.append(node(*chain[-2:]))
    cone = set(chain[2:])
    leaves = [node(chain[6*i+2], chain[6*i+5]) for i in range(count)]
    while True:
        cone.update(leaves)
        if len(leaves) == 1:
            break
        leaves = [node(leaves[j], leaves[j+1]) for j in range(0, len(leaves), 2)]
    assert len(cone) == 8*count - 3 and max(cone) == leaves[0]
    return cone


def table(cone, cutoff):
    """Return the index of one and the full table on the preceding labels."""
    root = len(cone) + 1
    unit = root + cutoff - 2
    edges = slots(cone)
    assert len(edges) == len(cone) and cutoff >= 3
    cells = {}
    for i, j in combinations(range(unit), 2):
        if (i, j) in edges:
            w = edges[i, j]
            cells[i, j] = unit if w == root else w
        else:
            cells[i, j] = max(root, j+1)
        assert j < cells[i, j] <= unit
    return unit, cells


def realize(unit, cells):
    """Construct the numeric table without using a CRT library."""
    entries = [None] * unit + [1]
    for i in reversed(range(unit)):
        x, modulus = 0, 1
        for j in range(i+1, unit):
            v = entries[j]
            residue = entries[cells[i, j]]
            x += modulus * ((residue-x) * pow(modulus, -1, v) % v)
            modulus *= v
        assert 0 <= x < modulus
        entries[i] = 2*modulus + x
    p = prod(entries)
    m = 2**(unit+1)
    assert 3*p <= 2**m
    entries[0] += p * (2**m // p + 1)
    assert entries[0].bit_length() == m+1
    for (i, j), out in cells.items():
        x, y = entries[i], entries[j]
        assert x > y > 1 and gcd(x, y) == 1
        assert x % y == entries[out]
    return entries[0], entries[1]


def integers(y, x):
    return x % y or None


def check_small():
    cutoff = 6
    sizes = [0]*4
    tests = 0
    for cone in graphs(4):
        sizes[len(cone) - 1] += 1
        edges = slots(cone)
        unit, cells = table(cone, cutoff)
        inputs = realize(unit, cells)
        for width in range(2, 6):
            for reads in (False, True):
                g = shortest((0, 1), len(cone)+1, width, reads,
                             lambda i, j: edges.get((i, j)))
                n = shortest(inputs, 1, width, reads, integers)
                assert min(g, cutoff) == min(n, cutoff)
                tests += 1
        assert shortest(inputs, 1, len(cone)+2, False, integers) == len(cone)
    assert sizes == [1, 2, 6, 25]
    print(f"Cones by size {sizes}. Matched {tests} bounded profiles below {cutoff} calls.")


def check_family(h, cutoff, numeric):
    cone = block_tree(h)
    unit, cells = table(cone, cutoff)
    if numeric:
        a, b = realize(unit, cells)
        inputs, goal, op = (a, b), 1, integers
        kind = f"{a.bit_length()}-bit maximum"
    else:
        inputs, goal, op = (0, 1), unit, lambda i, j: cells[i, j]
        kind = "abstract table"
    expected = [cutoff]*(h+1) + [len(cone)]
    for allowed in (False, True):
        got = [shortest(inputs, goal, k, allowed, op) for k in range(2, h+4)]
        assert got == expected, (h, cutoff, allowed, got)
    print(f"Height {h}, {kind}, minimum costs at widths 2 through {h+3} "
          f"with either reload rule {expected}.")


if __name__ == "__main__":
    check_small()
    for length in (5, 7, 10):
        check_family(0, length, True)
    check_family(1, 17, False)

#!/usr/bin/env python3
"""Exact finite checks for the quotient-chains paper and its companion note."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import factorial, gcd, isqrt, prod


@lru_cache(None)
def divisors(n):
    small = [d for d in range(1, isqrt(n)+1) if n % d == 0]
    return small + [n//d for d in reversed(small) if d*d != n]


def check_shifted(limit, counts):
    primes = {i for i in range(2, limit+1) if len(divisors(i)) == 2}
    for p in primes:
        for q in primes:
            if not 2*q+1 < p < 3*q:
                continue
            a, b = p+1, 2*q+1
            if gcd(a, b) != 1:
                continue
            counts["shifted prime pairs"] += 1
            r = a % b
            assert r == p-2*q < q
            for y in [a, b, *range(1, r+1)]:
                assert a % y != 1
                assert (b % y == 1) == (y == 2)


def check_cells(limit, depth, counts):
    grid = sorted(((a, b) for a in range(2, limit+1)
                   for b in range(1, a) if gcd(a, b) == 1),
                  key=lambda pair: Fraction(pair[1], pair[0]))
    # Each node maps a grid index to a history cell. A cell records its
    # first index, size, chain product and both linear coefficients.
    left = dict.fromkeys(range(len(grid)), (0, len(grid), Fraction(1), 1, 0))
    right = dict.fromkeys(range(len(grid)), (0, len(grid), Fraction(1), 0, 1))

    def combine(X, Y):
        joint = defaultdict(list)
        for i in X.keys() & Y.keys():
            joint[X[i], Y[i]].append(i)
        selections = Counter()
        result = {}
        for (cx, cy), parent in joint.items():
            assert max(parent)-min(parent)+1 == len(parent)
            side = int(cx[1] > cy[1])
            chosen = (cx, cy)[side]
            selections[side, chosen] += 1
            assert selections[side, chosen] <= 2
            counts["parent cells selected twice"] += selections[side, chosen] == 2
            children = defaultdict(list)
            for i in parent:
                a, b = grid[i]
                x = cx[3]*a+cx[4]*b
                y = cy[3]*a+cy[4]*b
                q, z = divmod(x, y)
                if q and z:
                    children[q].append(i)
            weight = Fraction(0)
            for q, indices in children.items():
                assert max(indices)-min(indices)+1 == len(indices)
                f = min(q, len(children), Fraction(len(parent), len(indices)))
                weight += Fraction(1, f*f)
                cost = chosen[2]*f
                assert cost*len(indices) <= len(grid)
                cell = (min(indices), len(indices), cost,
                        cx[3]-q*cy[3], cx[4]-q*cy[4])
                result.update(dict.fromkeys(indices, cell))
                counts["productive history cells"] += 1
                counts["capped quotient cells"] += f < q
            # At exponent 2, zeta(2) + 2 < 4.
            assert weight <= 4
        return result

    def walk(nodes, edges, remaining):
        if not remaining:
            return
        for x, y in permutations(range(len(nodes)), 2):
            if (x, y) in edges:
                continue
            node = combine(nodes[x], nodes[y])
            if node:
                counts["nonempty graph extensions"] += 1
                walk(nodes+[node], edges | {(x, y)}, remaining-1)

    walk([left, right], set(), depth)


def choices(x, z, j):
    return [d for d in divisors(x-z)
            if d > z and z << j <= d < z << (j+1)]


def check_reverse(limit, counts):
    # Reconstruct each pair without consulting the forward operand list.
    def walk(x, y, labels, ordinary, scales, original):
        if y in (1, 2):
            u, v = x, y
            assert x*ordinary <= original[0]
            assert y << scales <= original[1]
            for label in reversed(labels):
                if isinstance(label, int):
                    u, v = label*u+v, u
                else:
                    j, rank = label
                    u, v = u, choices(u, v, j)[rank-1]
            assert (u, v) == original
            counts["recovered paths"] += 1
            return
        h, z = divmod(x, y)
        if not z:
            return
        walk(y, z, labels+[h], ordinary*h, scales, original)
        j = (y//z).bit_length()-1
        rank = choices(x, z, j).index(y)+1
        counts["noninitial divisor ranks"] += rank > 1
        walk(x, z, labels+[(j, rank)], ordinary, scales+j, original)

    for x in range(3, limit+1):
        for y in range(1, x):
            if gcd(x, y) == 1:
                walk(x, y, [], 1, 0, (x, y))


def check_graph(values, edges, counts):
    # Use the given order on just the ancestors of this output.
    last = len(values)-1
    needed = {last}
    cases = {}
    supplied = {last: values[last]}
    full_cost = ranks = interval_labels = saved = 1
    shrink = Fraction(1)
    path = set()
    node = last
    while node >= 2:
        path.add(node)
        node = edges[node][1]
    shared = 1
    for i in range(last, 1, -1):
        if i not in needed:
            continue
        l, r = edges[i]
        x, y, z = values[l], values[r], values[i]
        if l in needed and r in needed:
            saved *= z
            shared *= y if i in path else z
            counts["both operands used later"] += 1
            continue
        shrink *= Fraction(y, z)
        if l in needed:
            j = (y//z).bit_length()-1
            rank = choices(x, z, j).index(y)+1
            cases[i] = (j, rank)
            full_cost *= (j+1)*rank
            ranks *= rank
            interval_labels *= j+1
        else:
            cases[i] = x//y
            full_cost *= x//y
            if r not in needed:
                supplied[r] = y
                full_cost *= y
        needed.update((l, r))

    # Recover without access to the operand values or their order of last use.
    known = supplied.copy()
    while cases:
        for i, data in sorted(cases.items()):
            l, r = edges[i]
            if i in known and isinstance(data, int) and r in known:
                known[l] = known[r]*data + known[i]
            elif i in known and isinstance(data, tuple) and l in known:
                j, rank = data
                known[r] = choices(known[l], known[i], j)[rank-1]
            else:
                continue
            del cases[i]
            break
        else:
            raise AssertionError("stalled reconstruction")
    assert set(known) == needed
    assert all(known[i] == values[i] for i in needed)
    base = Fraction(values[0]*values[1]*saved, values[last]) / shrink
    assert full_cost <= base*ranks*interval_labels
    assert base <= max(values[:2])*shared
    counts["recovered graphs"] += 1


def check_last_uses(limit, depth, counts):
    def walk(values, edges):
        if len(values) == depth+2:
            return
        for l, r in permutations(range(len(values)), 2):
            z = values[l] % values[r]
            if not z or z in values:
                continue
            more = values+(z,), edges+((l, r),)
            if z <= 2:
                check_graph(*more, counts)
            else:
                walk(*more)

    for a in range(3, limit+1):
        for b in range(3, a):
            if gcd(a, b) == 1:
                walk((a, b), (None, None))


def check_records(limit, depth, counts):
    """Exhaust strict graphs on an unfiltered grid, including repeated calls.

    For every hit we try all reverse topological orders of the ancestors,
    every intermediate cut, and every admissible reference history.
    """
    grid = sorted(((a, b) for a in range(3, limit+1) for b in range(1, a)),
                  key=lambda p: Fraction(p[1], p[0]))

    # A value and its history cell, represented by [lo, hi], two row
    # coefficients, the chain price and the labels in decoding order.
    left = {i: (a, (0, len(grid)-1, 1, 0, 1, ())) for i, (a, _) in enumerate(grid)}
    right = {i: (b, (0, len(grid)-1, 0, 1, 1, ())) for i, (_, b) in enumerate(grid)}

    def width(cell):
        return cell[1]-cell[0]+1

    def side(cell, other):
        assert width(cell) <= width(other)
        if other[0] <= cell[0] <= other[1]:
            return 0
        assert other[0] <= cell[1] <= other[1]
        return 1

    def combine(U, V):
        groups = defaultdict(lambda: defaultdict(list))
        for i in U.keys() & V.keys():
            x, u = U[i]
            y, v = V[i]
            q, z = divmod(x, y)
            if q and z:
                groups[u, v][q].append(i)
        result, seen = {}, {}
        for (u, v), children in groups.items():
            direction = int(width(v) < width(u))
            small, large = (v, u) if direction else (u, v)
            tag = 2*direction + side(small, large)
            order = sorted(children, key=lambda q: (-len(children[q]), q))
            for rank, q in enumerate(order, 1):
                I = children[q]
                assert max(I)-min(I)+1 == len(I)
                assert rank*len(I) <= sum(map(len, children.values()))
                counts["frequency rank saves over quotient"] += rank < q
                digit = tag + 4*min(2*(q-1), 2*(rank-1)+1)
                chain = small[4]*min(q, rank)
                code = (digit,) + small[5]
                assert code not in seen
                seen[code] = (u, v, q)
                assert prod(1+t for t in code) <= 8**len(code)*chain
                P, Q = u[2]-q*v[2], u[3]-q*v[3]
                cell = (min(I), max(I), P, Q, chain, code)
                for i in I:
                    z = U[i][0] % V[i][0]
                    assert P*grid[i][0]+Q*grid[i][1] == z
                    result[i] = (z, cell)
        return result

    def hits(nodes, edges):
        k = len(edges)-2
        root = k+1
        ancestors = {root}
        for i in range(root, 1, -1):
            if i in ancestors:
                ancestors.update(edges[i])
        records, fixed = {}, {}
        for j in set.intersection(*(set(node) for node in nodes)):
            w = nodes[root][j][0]
            if w > 2:
                continue
            counts["strict hits tested"] += 1
            counts["strict noncoprime hits"] += gcd(*grid[j]) > 1
            val, hist = zip(*(node[j] for node in nodes))
            a, b = grid[j]

            def visit(rest, cut, mark, given, modes, first, second, cost, D, R):
                reserve = prod(val[v] for v in cut if v != mark)
                assert mark in cut and 0 < cost <= reserve*D*R
                assert w % gcd(*(val[v] for v in cut)) == 0
                if len(cut) >= 3:
                    counts["wide cuts"] += 1
                back = tuple(val[v]-1 if v in given else 0 for v in range(k+2))
                back += tuple(first) + tuple(second)
                assert len(back) == 3*k+2 and prod(1+t for t in back) == cost
                for u, cell in enumerate(hist):
                    if any(width(hist[v]) < width(cell) for v in cut):
                        continue
                    bits = tuple(side(cell, hist[v]) if v in cut else 0 for v in range(k+2))
                    key = (root, w, u, frozenset(cut), bits, frozenset(given), tuple(modes),
                           cell[5] + (0,)*(k-len(cell[5])) + back)
                    decoded = tuple((val[v], hist[v][2:4]) for v in sorted(cut))
                    assert records.setdefault(key, decoded) == decoded
                    assert fixed.setdefault((key, a), b) == b
                    counts["joint records tested"] += 1
                if not rest:
                    assert cut == {0, 1}
                    counts["reverse orders"] += 1
                    return
                allowed = rest - set().union(*(edges[i] for i in rest))
                assert allowed and allowed <= cut
                for i in allowed:
                    l, r = edges[i]
                    x, y, z = val[l], val[r], val[i]
                    f, s, m, supplies = first.copy(), second.copy(), modes.copy(), given.copy()
                    cost1, D1, R1 = cost, D, R
                    if l not in cut:
                        m[i-2], f[i-2] = 1, x//y-1
                        cost1 *= x//y
                        if r not in cut:
                            assert r not in supplies
                            supplies.add(r)
                            cost1 *= y
                    elif r in cut:
                        D1 *= y if mark == i else z
                    else:
                        t = (y//z).bit_length()-1
                        ir = choices(x, z, t).index(y)
                        fr = [d for d in divisors(x-z) if d > z].index(y)
                        if 1+fr <= (1+ir)*(1+t):
                            m[i-2], s[i-2] = 2, fr
                        else:
                            m[i-2], f[i-2], s[i-2] = 3, t, ir
                            counts["local rank strictly cheaper"] += 1
                        price = (1+f[i-2])*(1+s[i-2])
                        R1 *= price
                        cost1 *= price
                    visit(rest-{i}, (cut-{i}) | {l, r}, r if mark == i else mark,
                          supplies, m, f, s, cost1, D1, R1)
            visit(ancestors-{0, 1}, {root}, root, set(), [0]*k, [0]*k, [0]*k, 1, 1, 1)

    def walk(nodes, edges, live):
        if len(edges) == depth+2:
            return
        for l, r in permutations(range(len(nodes)), 2):
            new = combine(nodes[l], nodes[r])
            if live & new.keys():
                child = nodes+[new]
                program = edges+[(l, r)]
                hits(child, program)
                walk(child, program, live & new.keys())

    walk([left, right], [None, None], set(range(len(grid))))


def check_supports(depth, counts):
    """Enumerate also the disconnected and nonproductive syntactic supports."""
    level = {frozenset(("a", "b"))}
    for k in range(depth+1):
        n = k+2
        codes = set()
        for support in level:
            assert len(support) == n
            for labelling in permutations(support):
                address = {e: j for j, e in enumerate(labelling)}
                code = tuple(e if isinstance(e, str) else tuple(address[t] for t in e)
                             for e in labelling)
                assert code not in codes
                codes.add(code)
        assert len(codes) == len(level)*factorial(n) <= (2+n*n)**n
        assert len(level) <= 18**n*factorial(n)
        counts[f"supports with {k} calls"] = len(level)
        counts["distinct labelled tables"] += len(codes)
        if k < depth:
            level = {s | {pair} for s in level for pair in product(s, repeat=2) if pair not in s}


def check_projection(limit, depth, counts):
    """Check every advice mode and supplied subset for each realized graph and root.

    Keep one strict example on the grid per (ordered program, root).
    Vertex indices may repeat the same expression. The projection uses
    expressions as vertices and a separate equation per activated mode.
    """
    def recover(equations, supplied, root):
        known = {root} | supplied
        while True:
            previous = len(known)
            for x, y, z, mode in equations:
                if x in known and y in known:
                    known.add(z)
                if z in known:
                    if mode == 1 and y in known:
                        known.add(x)
                    elif mode in (2, 3) and x in known:
                        known.add(y)
            if len(known) == previous:
                return known

    def visit(values, edges):
        for j, z in enumerate(values):
            if z <= 2:
                examples.setdefault((edges, j), values)
        if len(edges) == depth:
            return
        for l, r in permutations(range(len(values)), 2):
            if values[l] > values[r] and (z := values[l] % values[r]):
                visit(values+(z,), edges+((l, r),))

    examples = {}
    for a in range(3, limit+1):
        for b in range(1, a):
            visit((a, b), ())

    for (edges, root), values in examples.items():
        counts["guide witnesses"] += 1
        names = ["a", "b"]
        weights = []
        for j, (l, r) in enumerate(edges, 2):
            names.append((names[l], names[r]))
            x, y, z = values[l], values[r], values[j]
            level = (y//z).bit_length()-1
            whole = [d for d in divisors(x-z) if d > z]
            local = choices(x, z, level)
            weights.append((1, x//y, 1+whole.index(y), (1+level)*(1+local.index(y))))
        val = dict(zip(names, values))
        assert all(val[e] == v for e, v in zip(names, values))
        supplies = []
        for mask in range(1 << len(values)):
            given = {j for j in range(len(values)) if (mask >> j) & 1}
            image = {names[j] for j in given}
            supplies.append((given, image, prod(values[j] for j in given),
                             prod(val[e] for e in image)))
        for modes in product(range(4), repeat=len(edges)):
            lines = [(l, r, j, m) for j, ((l, r), m) in enumerate(zip(edges, modes), 2)]
            projected = {}
            full_price = 1
            for l, r, j, m in lines:
                key = names[l], names[r], names[j], m
                charge = weights[j-2][m]
                assert projected.setdefault(key, charge) == charge
                full_price *= charge
            shared_price = prod(projected.values())
            multi = len({(e, m) for _, _, e, m in projected if m})
            counts["same expression with distinct paid modes"] += (
                multi > len({e for _, _, e, m in projected if m}))
            for given, image, old, new in supplies:
                known = recover(lines, given, root)
                transferred = recover(projected, image, names[root])
                assert {names[j] for j in known} <= transferred
                assert 0 < new*shared_price <= old*full_price
                counts["projected guides"] += 1
                counts["strictly cheaper guides"] += new*shared_price < old*full_price
    assert counts["same expression with distinct paid modes"]
    assert counts["strictly cheaper guides"]


if __name__ == "__main__":
    counts = Counter()
    check_shifted(1000, counts)
    check_cells(60, 5, counts)
    check_reverse(130, counts)
    check_last_uses(50, 6, counts)
    check_records(32, 4, counts)
    check_supports(3, counts)
    check_projection(12, 3, counts)
    for t in range(1, 101):
        a = 60*t-1
        y = a-5
        for z in range(5, 0, -1):
            assert a % y == z
            if z < 5:
                assert choices(a, z, (y//z).bit_length()-1)[0] == y
            y = z
    for key, count in sorted(counts.items()):
        print(f"{key}: {count}")

#!/usr/bin/env python3
"""Finite cross-checks for Euclidean steps with multipliers and cancellation."""
from collections import Counter
from functools import lru_cache
from math import gcd

ALPHABET = (1, 2, 3, 5, 6, 10, 15, 30)


def update(a, x, y):
    q, r = divmod(a * (x % y), y)
    f = gcd(a, q)
    assert not r % f
    return r // f


def codes():
    """Reverse every coprime output, including optional shears."""
    checked = nonmax = sheared = dead = 0
    for x in range(2, 97):
        for y in range(2, x):
            if gcd(x, y) != 1:
                continue
            for j in range(4):
                w, v = (y, x % y) if j == 0 else (x % y + j * y, y)
                for a in ALPHABET:
                    q, r = divmod(a * v, w)
                    g = gcd(a, q)
                    if not j:
                        m, residue = divmod(a * x, y)
                        assert residue // gcd(m, a) == update(a, x, y)
                    for f in range(1, g + 1):
                        if g % f:
                            continue
                        z = r // f
                        b = a // f
                        assert r == f * z < w
                        assert z == b * v - (q // f) * w == b * v % w
                        assert gcd(w, z) == gcd(w, b)
                        if gcd(w, z) != 1:
                            dead += 1
                            continue
                        u = z * pow(b, -1, w) % w
                        s, t = (w - j * u, u) if j else (u, w)
                        assert 0 <= s < t and ((x // y) * t + s, t) == (x, y)
                        checked += 1
                        nonmax += f < g
                        sheared += j > 0
    print(f"Decoded {checked} predecessors, including {nonmax} nonmaximal factors "
          f"and {sheared} sheared steps. Excluded {dead} nonprimitive outputs.")


def reduce_list(possible):
    """Deterministic greedy cover with ties broken by the smaller multiplier."""
    todo = set().union(*possible.values())
    chosen = []
    while todo:
        i = min(possible, key=lambda a: (-len(todo & possible[a]), a))
        assert todo & possible[i]
        chosen.append(i)
        todo.difference_update(possible[i])
    return chosen


def cover():
    t = 6
    choices = range(1, 129)
    prepare = {a: set() for a in choices}
    boost = {a: set() for a in choices}
    all_pairs, units = set(), set()
    for w in range(36, 129):
        targets = {u for u in range(1, w) if gcd(u, w * t) == 1}
        good = {u for u in range(1, w) if gcd(u, w) == 1 and gcd(t * u // w, t) >= 2}
        for v in range(1, w):
            if gcd(v, w) != 1:
                continue
            p = v, w
            all_pairs.add(p)
            if gcd(w, t) == 1:
                units.add(p)
            reached, selected = set(), set()
            for a in choices:
                if gcd(a, w) != 1:
                    continue
                u = a * v % w
                if u in targets:
                    z = update(a, v, w)
                    assert z and u % z == 0 and gcd(z, t * w) == 1
                    prepare[a].add(p)
                    reached.add(u)
                if p in units and gcd(t, t * a * v // w) >= 2:
                    z = update(t * a, v, w)
                    assert 0 < 2 * z < w and gcd(z, w) == 1
                    boost[a].add(p)
                    selected.add(u)
            assert reached == targets
            if p in units:
                assert selected == good
    first, second = reduce_list(prepare), reduce_list(boost)
    assert set().union(*(prepare[a] for a in first)) == all_pairs
    assert set().union(*(boost[a] for a in second)) == units
    for v, w in sorted(all_pairs):
        a = next(a for a in first if (v, w) in prepare[a])
        z = update(a, v, w)
        if z >= 36:
            b = next(b for b in second if (w % z, z) in boost[b])
            u = update(t * b, w, z)
            assert 0 < 2 * u < z < w and gcd(z, u) == 1
    print(f"Preparation on {len(all_pairs)} pairs with {first}.")
    print(f"Reduction on {len(units)} pairs with {[t * a for a in second]}.")


@lru_cache(None)
def best(v, y):
    if y == 1:
        return ()
    options = []
    for a in ALPHABET:
        z = update(a, v, y)
        if z and gcd(z, y) == 1:
            options.append((a,) + best(y % z, z))
    return min(options, key=lambda c: (len(c), c))


def accepts(x, y, c):
    for a in c:
        if y <= 1:
            return False
        q, r = divmod(a * x, y)
        x, y = y, r // gcd(a, q)
    return y == 1


def enumerate_pairs():
    print("Alphabet", ALPHABET)
    print("bits pairs worst assigned accepted word")
    for n in range(4, 10):
        domain = [(x, y) for x in range(1 << (n - 1), 1 << n)
                  for y in range(1 << (n - 1), x) if gcd(x, y) == 1]
        counts = Counter()
        for x, y in domain:
            c = best(x % y, y)
            assert accepts(x, y, c)
            counts[c] += 1
        word = min(counts, key=lambda c: (-counts[c], c))
        hits = sum(accepts(x, y, word) for x, y in domain)
        assert hits >= counts[word]
        print(n, len(domain), max(map(len, counts)), counts[word], hits, word)


def main():
    assert update(6, 18, 13) == 2 and accepts(18, 13, (6, 1))
    assert update(2, 13, 8) == 2
    codes()
    cover()
    enumerate_pairs()


if __name__ == "__main__":
    main()

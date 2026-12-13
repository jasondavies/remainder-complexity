#!/usr/bin/env python3
"""Finite checks for paper/lucas-gcd.tex and ShortGCD/Lucas.

The closure and chain tests know the indices. The search below receives
only two integers. We record every zero test and arithmetic operation of
the specialized search, then replay each trace at a different scale.
The continuously advancing Euclidean walk provides a fallback in these
tests. The much larger general-purpose accelerator is proved in Lean.
"""

from math import gcd
from random import Random


def sequence(c, n, g=1):
    values = [0, g]
    for _ in range(1, n):
        values.append(c * values[-1] + values[-2])
    return values


def shift(d):
    return (2**(d + 1) + 2) // 3


def chain(target):
    """A serial derivation of the entry at the requested shift."""
    if target <= 1:
        return []
    if target <= 3:
        return list(range(target - 1))
    peak = (target + 1) // 2
    if (target - peak) % 2 == 0:
        peak += 1
    j = 2 * peak - target
    assert 0 <= j <= 3 and (peak - j) % 2 == 1
    return chain(peak) + [j]


def check_chain(c, n, g, values):
    """Replay an explicit short chain and check its divisors and cost."""
    unit = 2 if c == 1 else 1
    d = 0
    while shift(d) + unit < n:
        d += 1
    if n <= 3:
        t = 1
    else:
        t = min(n - 1, shift(d))
        if t % 2 != shift(d) % 2:
            t -= 1
    a, b = values[n], values[n-1]
    store = [a, b]
    calls = 0
    for j in chain(t):
        if store[-1] == g:
            break
        assert store[-1] > 0
        store.append(store[j] % store[-1])
        calls += 1
    z = store[-1]
    assert calls <= d
    if z != g:
        assert z == c * g
        z = store[(n + 1) % 2] % z
        calls += 1
    assert z == g and d <= calls <= d + int(c > 1)


def check_closure():
    count = chains = 0
    for c in (1, 2, 3, 7, 101):
        g = c + 5
        values = sequence(c, 600, g)
        for n in range(2, len(values)):
            check_chain(c, n, g, values)
            chains += 1
            if n > 55:
                continue
            store = {values[n], values[n-1]}
            for d in range(7):
                least = min(x for x in store if x)
                if shift(d) < n:
                    assert least == values[n - shift(d)]
                if c == 1:
                    assert (g in store) == (n <= shift(d) + 2)
                if g in store:
                    assert n <= shift(d) + (2 if c == 1 else 1)
                count += 1
                if d < 6 and g not in store:
                    store.update({x % y for y in store if y for x in store})
    print(f"Checked {count} parallel closures through depth 6 and "
          f"{chains} serial chains through index 600.")


class Search:
    """Wires are indices in a trace, initially just 0 and 1 for the inputs."""

    def __init__(self, a, b):
        self.data = [a, b]
        self.trace = []

    def zero(self, x):
        value = self.data[x] == 0
        self.trace.append(("test", x, value))
        return value

    def mod(self, x, y):
        if self.zero(y):
            return x
        self.trace.append(("rem", x, y))
        self.data.append(self.data[x] % self.data[y])
        return len(self.data) - 1

    def same(self, x, y):
        return self.zero(self.mod(x, y)) and self.zero(self.mod(y, x))

    def le(self, x, y):
        return self.zero(x) or not self.same(self.mod(y, x), y)

    def turn(self, pair, steps=1):
        a, b = pair
        for _ in range(steps):
            if not self.zero(b):
                a, b = b, self.mod(a, b)
        return a, b

    def back(self, z, y):
        w = self.mod(z, y)
        return y if self.zero(w) else w

    def project(self, pair, z):
        x, y = (self.mod(t, z) for t in pair)
        if self.zero(y):
            return z if self.zero(x) else self.back(z, x)
        return self.back(z, y) if self.le(x, y) else y

    def shrink(self, a, d, z):
        x, y = self.project(a, z), self.project(d, z)
        return x if self.le(x, y) else y

    def probe(self, a, p):
        x, y = (self.mod(t, p[0]) for t in a)
        z = self.mod(p[0], x)
        w = self.mod(y, z)
        ok = not (self.le(x, p[1]) or self.le(p[1], y) or self.zero(w))
        return (z, w), ok

    def boot(self, pair):
        tail = self.turn(pair, 10)
        a = tail if self.zero(tail[1]) else pair
        return (a, self.turn(pair, 2), self.turn(pair, 4),
                self.turn(pair, 6), self.mod(pair[0], pair[0]))

    def step(self, state):
        a, b, d, e, z = state
        if self.zero(z):
            w, ok = self.probe(b, e)
            if (ok and self.probe(a, e)[1] and self.probe(e, w)[1]
                    and self.probe(d, w)[1]):
                return a, d, e, w, z
            return a, b, d, e, w[0]
        return d, b, e, self.probe(a, d)[0], self.shrink(a, e, z)

    def done(self, state):
        a, _, d, _, z = state
        return self.zero(a[1]) or (
            not self.zero(z) and self.same(self.turn(a, 4)[0], d[0]))

    def read(self, state):
        a, _, _, e, z = state
        if self.zero(a[1]):
            return a[0]
        z = self.shrink(a, e, z)
        z = self.shrink(a, self.turn(a, 6), z)
        return self.shrink(a, self.turn(a, 3), z)

    def direct(self):
        state = self.boot((0, 1))
        passes = 0
        while not self.done(state):
            state = self.step(state)
            passes += 1
            assert passes <= 1000
        return self.read(state), passes

    def restarted(self):
        original = (1, 0) if self.le(0, 1) else (0, 1)
        mark = walk = original
        goal = walk[1]
        state = self.boot(walk)
        passes = 0
        while not self.zero(walk[1]):
            out = self.read(state)
            if self.zero(self.mod(0, out)) and self.zero(self.mod(1, out)):
                return out, passes
            walk = self.turn(walk)
            if self.same(mark[1], goal):
                mark, goal, state = original, walk[1], self.boot(walk)
            else:
                mark, state = self.turn(mark), self.step(state)
            passes += 1
        return walk[0], passes

    def replay(self, out):
        a, b = self.data[:2]
        values = [13*a, 13*b]
        for op, i, j in self.trace:
            if op == "test":
                assert (values[i] == 0) == j
            else:
                assert op == "rem" and values[j] > 0
                values.append(values[i] % values[j])
        assert values[out] == 13 * gcd(a, b)
        assert all(v == 13*x for v, x in zip(values, self.data, strict=True))
        return len(values) - 2


def check_search():
    count = calls = largest = 0
    # Exercise both sides of the four look-ahead thresholds.
    u, v = 4, 2
    indices = set(range(1, 121))
    while 2*u + v < 2000:
        for pos in (2*u+v, 2*u+2*v, 3*u+v, 3*u+2*v):
            indices.update(range(pos-1, pos+5))
        u, v = u+v, u
    for c in (1, 2, 3, 7, 101):
        values = sequence(c, max(indices), c+1)
        for n in sorted(indices):
            search = Search(values[n], values[n-1])
            out, steps = search.direct()
            assert steps <= 4*n.bit_length()
            calls += search.replay(out)
            count += 1
            largest = max(largest, steps)
    print(f"Replayed {calls} remainders on {count} scaled Lucas pairs. "
          f"The longest search used {largest} passes.")


def check_example():
    """Reconstruct the Fibonacci 466 table from values, without feeding gaps to the search."""
    f = sequence(1, 466)
    p = Search(f[-1], f[-2])
    state = p.boot((0, 1))

    def index(slot):
        # Choose index 1 for the repeated value 1.
        return f.index(p.data[slot])

    rows = []
    for _ in range(1 + 4 * (466).bit_length()):
        a, _, d, e, z = state
        if index(z):
            t = index(a[0])
            u = t - index(d[0])
            v = t - u - index(e[0])
            rows.append((t, u, v, index(z), index(p.shrink(a, e, z))))
        if p.done(state):
            break
        state = p.step(state)
    assert rows == [(466, 110, 68, 178, 69), (356, 68, 42, 69, 31),
                    (288, 42, 26, 31, 23), (246, 26, 16, 23, 15),
                    (220, 16, 10, 15, 9), (204, 10, 6, 9, 5),
                    (194, 6, 4, 5, 3), (188, 4, 2, 3, 1)]
    assert p.done(state)
    p.replay(p.read(state))
    print("Reconstructed the eight return passes for Fibonacci index 466.")


def check_restarts():
    count = calls = won = 0
    rng = Random(3701)
    for c in (1, 2, 29):
        for n in (3, 27, 117, 700):
            values = sequence(c, n, c+3)
            for j in (0, 3, 8, 17, 38):
                a, b = values[n], values[n-1]
                for _ in range(j):
                    a, b = rng.randint(1, 1000)*a + b, a
                if j % 2:
                    a, b = b, a
                search = Search(a, b)
                out, steps = search.restarted()
                assert steps <= 3*(j + 4*n.bit_length())
                calls += search.replay(out)
                count += 1
                if steps + 2 < n:
                    won += 1
    assert won
    print(f"Replayed {calls} remainders with restarts on {count} pairs "
          f"with prefixes of up to 38 divisions.")

    sample = [(a, b) for a in range(9) for b in range(9)]
    sample += [(rng.getrandbits(90), rng.getrandbits(88)) for _ in range(25)]
    for a, b in sample:
        search = Search(a, b)
        out, _ = search.restarted()
        search.replay(out)
    print(f"Checked verification and fallback on {len(sample)} additional pairs, "
          "including zero and equal arguments.")


if __name__ == "__main__":
    check_closure()
    check_search()
    check_example()
    check_restarts()

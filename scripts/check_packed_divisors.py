#!/usr/bin/env python3
"""Reproducible finite checks accompanying packed-divisors.tex.

Only the physical probes start at clock and data entries and replay lists
of remainders. Other tests isolate the algebra, including a reduced-size
example of the universal multiplier list, and exact small graph counts.
Run without Python's -O flag so all invariants are checked.
"""

from collections import Counter, deque
from fractions import Fraction
from math import comb, factorial, gcd, prod
from random import Random

from check_fixed_register import Circuit, Layer, fib

if not __debug__:
    raise RuntimeError("run with assertions enabled")


class ExtraLayer(Layer):
    def __init__(self, net, bits, n=1):
        super().__init__(net, bits, [0, 1])
        # A smaller integral scale suffices for these local probes.
        top = 514 + 64*n
        self.grids = [fib(j)*self.Z//2**24 for j in (top, top-1, top-64, top-65)]
        self.E = self.grids[0]
        self.H = 2**24*self.E
        self.next_H = 2**24*self.grids[2]
        self.units = [65536*e//self.B**24 for e in self.grids]

    def reciprocal(self, y, counts):
        """Probe B^2/y with two possible margins, returning Q and its wires."""
        assert self.B <= y <= 5*self.B
        first = self.amp(self.word(y)[0], 2**24, self.B**15, 2**20)
        a = self.rem(self.clean(2**19, self.B**8, 2**20), first)
        divisor = self.rem(a, self.clean(2**19))
        assert divisor.value*self.B == 65536*y*self.E
        for shift in (1, 2049):
            dividend = self.clean(shift, self.B, 65536)
            remainder = self.rem(dividend, divisor)
            if 512*self.E <= remainder.value <= divisor.value-256*self.E:
                break
        else:
            raise AssertionError("neither margin holds")
        counts[shift] += 1
        q = dividend.value//divisor.value
        assert self.B**2//y <= q <= min(self.B, self.B**2//y+1)
        out = []
        for unit in self.word(1):
            perturbed = self.rem(a, self.shift(unit, 2**24, 2**19, True))
            plus = self.clean(shift+64, self.B, 65536)
            r = self.rem(plus, perturbed)
            assert plus.value//perturbed.value == q
            out.append(self.rem(self.clean(96), self.rem(r, remainder)))
        return q, self.emit_word(out, q)

    def static(self, stored, delta, a, n):
        """Five remainders attach the moving center. Convert to both word wires."""
        base = self.rem(self.data(delta*self.Z), self.clean(4*2**24))
        assert 17*self.H <= 8*base.value <= 18*self.H
        moved = self.rem(stored, self.clean(4*2**24))
        x = self.rem(self.clean(4*2**24), base)
        y = self.rem(self.clean(3*2**24), x)
        raw = self.rem(moved, y)
        assert raw.value == self.H + a*self.Z//(256*self.B**24)
        wires = [self.read(Fraction(fib(i+64*n)), 1, raw) for i in (514, 513)]
        return self.emit_word(wires, a)


def common_phase(b, n):
    lo, hi = b, 2*b
    for j in reversed(range(n+1)):
        f = fib(514+64*j)
        assert lo+8*f <= hi
        a = 4*f*(lo//(4*f)+1)+17*f//8+1
        assert lo <= a <= a+f//16 <= hi
        lo, hi = a, a+f//16
    for j in range(n+1):
        f = fib(514+64*j)
        assert 17*f <= 8*(lo % (4*f)) <= 18*f
    return lo


def verify_circuits():
    rng = Random(8170)
    net = Circuit()
    layer = ExtraLayer(net, 64)
    b, u = layer.B, 16
    counts, outputs = Counter(), []
    for y in [1, 2, 3, u**3-1, u**3] + [
            Fraction(rng.randrange(256, 256*u**3), 256) for _ in range(160)]:
        h = 1
        while h*y < u**12:
            h *= 2
        v = u**4*h*y
        q, wires = layer.reciprocal(v, counts)
        outputs.extend(wires)
        q -= q*v > b*b
        assert q == b*b//v
        for x in (0, y, u**3, y-1, Fraction(rng.randrange(16*u**3), 16)):
            r = q*h*x//b
            m = u**4*r//b
            assert m <= x//y <= m+1
            assert m+((m+1)*y <= x) == x//y
    for y in [b, b+1, 5*b] + [rng.randrange(b, 5*b) for _ in range(75)]:
        q, wires = layer.reciprocal(y, counts)
        outputs.extend(wires)
        assert q-(q*y > b*b) == b*b//y
    assert counts[1] and counts[2049]
    outputs.extend(layer.clock_test())
    bits, ticks = 576, 4
    delta = common_phase(1 << bits, ticks)
    for n in range(1, ticks+1):
        layer = ExtraLayer(net, bits, n)
        for a in (0, 1, 1009, layer.B-1, layer.B):
            stored = layer.data(delta*layer.Z + a*layer.Z//(256*layer.B**24))
            outputs.extend(layer.static(stored, delta, a, n))
        outputs.extend(layer.clock_test())
    replay = net.replay([i for i, j in net.inputs])
    assert all(replay(w.index) == w.value for w in outputs)
    print(f"Replayed {len(net.ops)} remainders from clock and data entries. "
          f"Dividend choices {counts[1]} and {counts[2049]}, "
          f"20 stored reads at {ticks} clock indices.")


def packed(c, bits):
    assert min(c) >= 0 and sum(c) <= 1 << bits
    width = len(c)*bits+2
    d = 1 << width
    a = sum(v << (i*width) for i, v in enumerate(c))

    def evaluate(m):
        assert 0 <= m <= 1 << bits
        result = a % (d-m)
        assert result == sum(v*m**i for i, v in enumerate(c))
        return result

    return evaluate, d, a


# The six initial wires are m, D, f(D), f_1(D), S and E.
PROGRAM = (
    ("-", 1, 0),                        # D-m
    ("//", 2, 6), ("*", 7, 6), ("-", 2, 8),
    ("//", 9, 4), ("*", 10, 4), ("-", 9, 11),
    ("-", 1, 12),                       # D-log_code
    ("//", 3, 13), ("*", 14, 13), ("-", 3, 15),
    ("+", 16, 16), ("+", 17, 5), ("+", 5, 5), ("//", 18, 19),
)


def elementary(m, constants):
    assert len(constants) == 5 and len(PROGRAM) == 15
    wires = [m, *constants]
    bound = 3*max(constants)
    for op, i, j in PROGRAM:
        x, y = wires[i], wires[j]
        if op == "//":
            assert y > 0
            out = x//y
        elif op == "-":
            assert x >= y
            out = x-y
        elif op == "*":
            out = x*y
        else:
            assert op == "+"
            out = x+y
        assert 0 <= out <= bound
        wires.append(out)
    return wires[9], wires[12], wires[16], wires[20]


def log_weight(p, e, scale):
    """Certify the floor using the atanh series and its geometric tail."""
    z = Fraction(p-1, p+1)
    factor = Fraction(2*p**e, scale)
    term = z
    lower = 0
    for j in range(1000):
        lower += factor*term/(2*j+1)
        term *= z*z
        upper = lower + factor*term/(2*j+3)/(1-z*z)
        if int(lower) == int(upper):
            return int(lower)
    raise ArithmeticError("insufficient precision for logarithm weight")


def factor_polynomial(primes, e, scale):
    t = prod(primes)
    coeffs = [0]*((max(primes)-1)*e*e+1)
    for p in primes:
        a = p**e-1
        part = log_weight(p, e, scale)*(t//p)**e
        # 1 + a (1 + a (1 + a X^(p-1))^e)^e
        coeffs[0] += part
        for i in range(e+1):
            for j in range(i*e+1):
                coeffs[j*(p-1)] += comb(e, i)*comb(i*e, j)*a**(1+i+j)*part
    return coeffs


def verify_factors():
    # Reduced parameters. Exhaust the interval 0 <= m <= T L with L=128.
    primes, e, scale = [2, 3], 4, 2
    t = prod(primes)
    s = t**e
    c = factor_polynomial(primes, e, scale)
    order = 8
    denom = factorial(order)*s**order
    terms = [factorial(order)//factorial(i)*s**(order-i)*scale**i
             for i in range(order)] + [0]*(len(c)-order)
    bits = max(sum(c), sum(terms), s, 65536).bit_length()
    log_poly, radix, a = packed(c, bits)
    exp_poly, radix2, b = packed(terms, bits)
    assert radix == radix2
    cases = list(range(128*t+1)) + [65520+i for i in range(12)]
    for m in cases:
        log_code = log_poly(m) % s
        assert log_code == sum(log_weight(p, e, scale)*(t//p)**e
                               for p in primes if m % p == 0)
        result = (2*exp_poly(log_code)+denom)//(2*denom)
        assert result == gcd(t, m)
        assert elementary(m, (radix, a, b, s, denom)) == (
            log_poly(m), log_code, exp_poly(log_code), result)
    print(f"Packed polynomial extraction and the 15-operation program agree "
          f"with gcd on {len(cases)} inputs, including all of [0, {128*t}].")


def multiplier_list(t, length, gain):
    """Exhaust the rational grids, then use deterministic greedy covering."""
    good = [i for i in range(t) if gcd(i, t) >= gain]
    tests = [(p, q) for q in range(16*t, length+1)
             for p in range(1, q) if gcd(p, q) == 1]
    hits = [set() for _ in range(length)]
    for p, q in tests:
        count = 0
        for r in range(1, length):
            v = t*(p*r % q)
            i = v//q
            if i in good and q*i+t <= v <= q*(i+1)-t:
                hits[r].add((p, q))
                count += 1
        assert count*8*t >= length*len(good)
    chosen, left = [], set(tests)
    while left:
        r = max(range(1, length), key=lambda r: len(left & hits[r]))
        assert len(left & hits[r])*8*t >= len(left)*len(good)
        left.difference_update(hits[r])
        chosen.append(r)
    print(f"Covered all {len(tests)} reduced grids for T={t}, L={length} "
          f"with {len(chosen)} multipliers.")
    return chosen


def verify_real_cover(t, length, gain, choices):
    """Test every endpoint and one point per open interval of constant truth."""
    cuts = {Fraction(0), Fraction(1)}
    for r in choices:
        cuts.update(Fraction(i, t*r) for i in range(1, t*r))
    limit = min(16*t-1, length)
    for q in range(1, limit+1):
        for p in range(q+1):
            for sign in (-1, 1):
                b = Fraction(p*length + sign, q*length)
                if 0 < b < 1:
                    cuts.add(b)
    points = sorted(cuts)

    def meets(b):
        v, w = b.as_integer_ratio()
        return (any(min(q*v % w, -q*v % w)*length <= w
                    for q in range(1, limit+1)) or
                any(gcd(t, t*r*v//w) >= gain for r in choices))

    for a, b in zip(points, points[1:]):
        assert meets(a) and meets((a+b)/2)
    print(f"Real slopes covered for T={t}, L={length} on {len(points)-1} "
          "open intervals and all their left endpoints.")


def verify_contractions():
    t, length, gain = 6, 128, 2
    choices = multiplier_list(t, length, gain)
    assert choices
    verify_real_cover(t, length, gain, choices)
    rng, counts = Random(98433), Counter()
    for run in range(1000):
        g = rng.randint(1, 20)
        w = g*rng.randrange(1 << 28, 1 << 32)
        # Some moduli annihilate the first input. Use the other one there.
        x = w*rng.randint(2, 30) + (0 if run % 4 == 0 else rng.randrange(w//g)*g)
        y = rng.randint(1, x//g-1)*g
        while gcd(x, y) != g:
            y = rng.randint(1, x//g-1)*g
        while w > (t*length)**2*g:
            c = next(c for c in (x, y) if w//gcd(w, c) > t*length)
            counts["second"] += c == y
            v = c % w
            q = next(q for q in range(1, length+1)
                     if min(q*v % w, -q*v % w)*length <= w)
            p = (2*q*v+w)//(2*w)
            assert gcd(p, q) == 1 and p <= q
            if q < 16*t:
                z = abs(q*v-p*w)
                assert 0 < length*z <= w
                counts["short"] += 1
            else:
                r = next(r for r in choices if gcd(t, t*r*v//w) >= gain)
                m = t*r*v//w
                f = gcd(t, m)
                z = (t*r//f)*v-(m//f)*w
                assert f*z == t*r*v % w and 0 < f*z < w
                counts["hit"] += 1
            assert z % g == 0 and gain*z <= w
            w = z
            if run % 2 == 0:
                break
        n = x.bit_length()
        a, b, u = x//g, y//g, w//g
        divs = [gcd(u, a+i*b) for i in range(n)]
        assert u*factorial(n-1) % prod(divs) == 0
        i = next(i for i in range(n) if divs[i] <= 2*n)
        z = gcd(w, (x+i*y) % w)
        assert z == g*divs[i] and gcd(y, gcd(x, z)) == g
        counts["mix"] += i > 0
    assert all(counts[k] for k in ("short", "hit", "second", "mix"))
    print(f"Checked {counts['short']} small-denominator and {counts['hit']} "
          f"multiplier contractions, {counts['second']} uses of the second "
          f"input and {counts['mix']} nonzero companion indices in 1000 cleanups.")



def verify_minors():
    rng, tests = Random(438), 0
    d = 4
    stride = 2*(d+6)
    for _ in range(96):
        # A known coprime tail gives a prefix satisfying the large-value test.
        tail = (1 << 24000) + rng.getrandbits(24000)
        v = [tail-1, tail]
        for _ in range(8*stride):
            v.append(rng.randrange(1, 4)*v[-1]+v[-2])
        v.reverse()
        n = v[0].bit_length()
        h = n//64
        assert v[-1] > 2**(n-h)
        rows = [(1, 0), (0, 1)]
        for i in range(2, len(v)):
            q, rem = divmod(v[i-2], v[i-1])
            assert rem == v[i] and q > 0
            rows.append(tuple(a-q*b for a, b in zip(rows[-2], rows[-1])))
        m = (1 << (n//4))+rng.getrandbits(n//4)+1
        pivot = 1+4*stride
        small = []
        for side in (0, 5):
            indices = [1+j*stride for j in range(side, side+4)]
            for i in indices:
                assert abs(rows[i][1])*v[i-1] <= v[0] <= 2*abs(rows[i][1])*v[i-1]
            rng.shuffle(indices)
            i, j, k, ell = indices
            x, y = v[i] % m-v[j] % m, v[k] % m-v[ell] % m
            if min(abs(x), abs(y))*2**d < m:
                continue
            g = gcd(x, y)
            a, b = [y//g*(rows[i][a]-rows[j][a])-x//g*(rows[k][a]-rows[ell][a])
                    for a in range(2)]
            val = a*v[0]+b*v[1]
            assert val % m == 0
            left, right = abs(val*rows[pivot][1]), abs(b)*v[pivot]
            assert left > right if side == 0 else left < right
            small.append((a, b))
        if len(small) == 2:
            (a, b), (c, e) = small
            det = a*e-b*c
            assert det and det % m == 0
            tests += 1
    assert tests >= 40
    print(f"Opposite dominance gave {tests} nonzero determinant multiples.")


def shortest(a, b):
    """BFS on sets of positive values. Indices point from newest to oldest."""
    queue = deque([((a, b), ())])
    seen = {frozenset((a, b))}
    while queue:
        v, calls = queue.popleft()
        for i, x in enumerate(v):
            for j, y in enumerate(v):
                z = x % y
                if not z or z in v:
                    continue
                new = calls + ((i, j),)
                if z == 1:
                    return new
                key = frozenset((z, *v))
                if key not in seen:
                    seen.add(key)
                    queue.append(((z, *v), new))
    raise AssertionError("coprime inputs must generate 1")


def evaluate(graph, a, b):
    v = [a, b]
    for i, j in graph:
        x, y = v[i], v[j]
        z = x % y
        if not (x > y > z > 0) or z in v:
            return False
        v.insert(0, z)
    return v[0] == 1


def verify_graphs():
    for n in range(4, 8):
        x = 1 << (n-4)
        pool = range(8*x, 16*x)
        pairs = {(a, b) for a in pool for b in pool if b < a and gcd(a, b) == 1}
        image = set()
        for u in range(1, x+1):
            for v in range(1, x+1):
                if gcd(u, v) != 1:
                    continue
                s = u+v
                b = v+s*(8*x//s+1)
                assert (s+b, b) in pairs and (s+b, b) not in image
                image.add((s+b, b))
        assert len(image)*1024 >= 2**(2*n)
        witnesses = {p: shortest(*p) for p in sorted(pairs)}
        assert all(evaluate(g, *p) for p, g in witnesses.items())
        best, assigned = Counter(witnesses.values()).most_common(1)[0]
        hits = sum(len(g) == len(best) and evaluate(best, *p)
                   for p, g in witnesses.items())
        assert hits >= assigned and hits*len(set(witnesses.values())) >= len(pairs)
        print(f"{n} bits: exact BFS on {len(pairs)} ordered coprime pairs. "
              f"A {len(best)}-call graph is optimal on {hits}.")


if __name__ == "__main__":
    verify_circuits()
    verify_factors()
    verify_contractions()
    verify_minors()
    verify_graphs()

#!/usr/bin/env python3
"""Exact finite checks for paper/seeded-gcd.tex.

The physical floor test replays a remainder circuit including the
comparisons selecting the dividend and correcting the quotient.  Other
checks run the integer algorithm, the reader and the transfer formulas
at reduced sizes, using the same rational conventions as the paper.
The renewal check replays the selected branches at the full circuit scales
from two Fibonacci inputs. It checks the required coordinates on demand.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd
from random import Random

from check_fixed_register import (
    Circuit, Layer, approximation, bins, divide, fib, fibonacci_seed, supply, window,
)


def less(net, x, y):
    """Compare two nonnegative registers by looking only at zeros."""
    if not y.value:
        return False
    if not x.value:
        return True
    r = net.rem(x, y)
    return bool(r.value) and net.rem(r, x).value == 0


class Probe(Layer):
    lt = less

    def controlled(self, u, s):
        x = self.word(u)[0]
        d = self.amp(x, 2**24, self.B**8, 65536)
        a = self.amp(x, 2**24, self.B**8, 196608)
        l = self.B**16//s
        v = self.rem(self.clean(16384, l, 65536), d)
        shift = self.lt(v, self.clean(8192)) or self.lt(self.clean(57344), v)
        c = 49152 if shift else 16384
        A = self.clean(c, l, 65536)
        r = self.rem(A, d)
        assert 8192*self.E <= r.value <= 57344*self.E

        def trial(z, offset):
            dz = self.rem(a, self.shift(z, 2**24, 131072, True))
            plus = self.clean(c+64, l, 65536)
            h = self.rem(self.rem(plus, dz), r)
            return self.rem(self.amp(z, 2**24, offset, 96), h)

        # Compare m*s with u at center 32E in the same layer. If the
        # estimate is high we can even redo the probe at offset l+1.
        prod = trial(self.word(s)[0], l)
        over = self.lt(self.shift(x, 2**24, 32), prod)
        val = [trial(z, l+int(over)) for z in self.word(1)]
        return (shift, over), self.emit_word(val, u//s)


def check_floor():
    net = Circuit()
    layer = Probe(net, 64, [0, 1])
    B = layer.B
    pairs = Counter()
    outputs = []
    for s in (1, B):
        nums = {0, 1, B, B**2, B**2-1}
        for k in (0, 1, 13, B**2//s-1):
            for i in (0, 1, 2, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16):
                for sign in (-1, 0, 1):
                    x = (k+Fraction(i, 16))*s+Fraction(sign, 1 << 35)
                    if 0 <= x <= B**2:
                        nums.add(x)
        for u in sorted(nums):
            key, regs = layer.controlled(Fraction(u), s)
            pairs[key] += 1
            outputs.extend(regs)
    assert len(pairs) == 3 and not pairs[True, False]
    replay = net.replay([i for i, j in net.inputs])
    assert all(replay(z.index) == z.value for z in outputs)
    print(f"Floor checked {sum(pairs.values())} boundary cases by replaying "
          f"{len(net.ops)} remainder calls. {sum(n for (h, _), n in pairs.items() if h)} "
          f"shifts and {sum(n for (_, h), n in pairs.items() if h)} corrections.")


@lru_cache(maxsize=8192)
def rows(a, b, D):
    """Choose a valid coprime row using only the two address bins."""
    p, q = approximation(a, b, D)
    g = gcd(p, q)
    p, q = p//g, q//g
    s = -pow(p, -1, q) % q
    r = (1+p*s)//q
    assert abs(q*b-p*a)*D**3 <= a
    assert 0 <= p <= q <= D**3 and 0 <= s < q and 1 <= r <= p+1
    assert q*r-p*s == 1
    return p, q, r, s


def block(x, y, D, bits, counts):
    """Abstract integer round with words represented as numerators over x."""
    assert D == 2**(D.bit_length()-1) and bits % (D.bit_length()-1) == 0
    u, v = x, y
    scale = 1
    g = gcd(x, y)
    while True:
        assert 0 < v < u <= x and x <= u*scale <= D*x
        a, b = bins(scale*u, scale*v, x, D)
        p, q, r, s = rows(a, b, D)
        z, c = abs(q*v-p*u), abs(s*v-r*u)
        assert gcd(z, c) == g and z < u and c < 2*u
        assert z*scale < x and c*scale < 2*D*x
        counts["rounds"] += 1
        if z == 0 or c == 0:
            counts["zero"] += 1
            return z+c, 0
        if z << bits < x:
            counts["transfers"] += 1
            return z, c
        val = scale*z
        target = val
        h = 0
        while target < x:
            target *= D
            h += 1
        assert h and scale*D**h <= 1 << bits
        amount, tail = divide(target, scale*c, x, D, h, z, c)
        counts["digits"] += h+1
        scale *= D**h
        assert tail == scale*(c-amount)
        if amount == c:
            counts["exact"] += 1
            return z, 0
        u, v = z, c-amount


def check_descent():
    counts = Counter()
    rng = Random(791)
    for i in range(2, 257):
        for j in range(1, i):
            assert block(i, j, 16, 64, counts) == (gcd(i, j), 0)
    for j in range(24):
        k = 600+17*j
        if j % 5:
            x = (rng.getrandbits(k) | 1 << k)*(j+1)
            y = rng.randrange(1, x//(j+1))*(j+1)
        else:
            x, y = fib(k), fib(k-1)
        g = gcd(x, y)
        while y:
            w, c = block(x, y, 16, 76, counts)
            assert gcd(w, c) == g and (c == 0 or (w << 76) < x)
            x, y = w, c % w
        assert x == g
    assert counts["exact"] and counts["zero"] and counts["transfers"]
    print(f"Gcd checked {counts['rounds']} rounds with {counts['digits']} "
          f"quotient digits and {counts['transfers']} transfers.")


def reader(c, w, d, n, nu, head):
    B = 1 << (8*d*n)
    M = B**128
    Z = w*M
    H = nu*Z
    L = 1024*H
    bar = (c+window(c, Z)) % Z
    assert 64*head <= Z
    total = phases = fixes = 0
    # Reduce a large dividend using the exact factorization Z=w*2^k.
    def reduced(x):
        return ((x >> (M.bit_length()-1)) % w)*M + (x & (M-1))

    for j in range(128):
        y = reduced(B**j*c)
        low = y < Z//4
        shift = window(y, Z)
        t = (y+shift) % Z
        assert Z//4 <= t <= 3*Z//4
        V = ((y+shift)*1024*nu) % L
        assert V == t*1024*nu
        phase = B*L % V < L//16
        phases += phase
        P = B*L+phase*(L//8)
        for f in (nu, fib(35)):
            delta = f*Z//(256*B**24)
            perturbed = ((y+shift)*1024*nu+delta) % L
            qwire = (P % V) % ((P-H) % perturbed)
            assert qwire == H+(B*Z//t)*delta
        q = B*Z//t
        p, _ = divide(q, B, B, 1 << d, 8*n, 1, B)
        high = t < p*w*B**127
        fixes += high
        digit = p-high
        assert digit == B*t//Z
        if j and shift:
            digit += -B//2 if low else B//2
        assert digit == B*reduced(B**j*bar)//Z
        total = total*B+digit*w
        assert total <= Z
    assert 0 < head+c % w < total-head
    assert bar % (total-head) == head+c % w
    return phases, fixes


def horner(coef, val, B, bound):
    assert 0 <= coef < B**180 and 2*B**16*val <= bound
    out = 0
    bits = B.bit_length()-1
    for k in reversed(range(180)):
        out = out*B + ((coef >> (k*bits)) % B)*val
        assert out <= bound
    assert out == coef*val
    return out


def check_transfer(advance):
    # Stress-test the transfer identities with a small increase in log2(B).
    # The program in the paper keeps B fixed between stages.
    d, n, w = 4, 16, 103
    b = 8*d*n
    B, newer = 1 << b, 1 << (b+advance)
    nu = fib(36)
    K = (1 << (b//2))*B**127
    K2 = (1 << ((b+advance)//2))*newer**127
    head = nu*K2*w
    Z = B**128*w
    assert 64*head <= Z
    phases = fixes = 0
    rng = Random(101)
    for c in (1, w, w-1, Z//4, Z//4-1, 3*Z//4+1, Z-1, Z+1,
              Z*(1 << 400)+rng.randrange(Z)):
        x = max(B**64*w+1, (c+2)//2)
        assert c < 2*x and w*B**64 < x
        limit = K*x
        for a in (1, 1024*nu*B**127):
            assert horner(a, c, B, limit//2) == a*c
        assert horner(nu*K2, w, B, limit//2) == head
        for coef in (nu*K2//(256*newer**24), newer**156):
            for e in (0, 1, newer-1, B**2):
                assert horner(coef, e*w, B, limit//2) == coef*e*w
        h, p = reader(c, w, d, n, nu, head)
        phases += h
        fixes += p
    kind = "across a base change" if advance else "at a fixed base"
    assert 0 < phases < 9*128 and 0 < fixes < 9*128
    print(f"Reader checked {9*128} positions {kind}, "
          f"{phases} shifted dividends and {fixes} reciprocal corrections.")


# One instance of the renewal lemma, at the full 24-layer scales.
# Request just the coordinates used downstream. None denotes the tag.
COPIES = 4092
RADIX = 16**27*(COPIES+4)
CUT = RADIX**2
SIZE = RADIX**6
CENTERS = [16**(25-t)*(COPIES+4)*RADIX**4 for t in range(25)]
TAG = 3*CENTERS[0]


def renew(net, get, x, y):
    """Realize a selected branch using only the input list and remainders."""
    rem = net.rem
    v0 = CENTERS[0]
    x_pair = (get(v0+1), get(v0-1))
    y_pair = (rem(get(None), get(2*v0)), rem(get(4*v0), get(None)))
    assert get(1).value == x and get(None).value == TAG*x+y

    @lru_cache(maxsize=None)
    def step(t, m, u, v):
        # Both signs of m*u+v. Wire pairs are centered at V_t * x.
        assert 0 <= m <= RADIX and t < 24
        unit = CENTERS[t+1]
        out = []
        for a, b in zip(reversed(u), reversed(v)):
            p = rem(get((16*m+5)*unit), a)
            q = rem(b, get(12*unit))
            out.append(rem(p, q))
        assert out[0].value+out[1].value == 2*unit*x
        return tuple(out)

    @lru_cache(maxsize=None)
    def times(t, u, m, digits):
        assert 0 <= m < RADIX**digits
        if not digits:
            return (get(CENTERS[t]),)*2
        a, b = divmod(m, RADIX)
        prefix = times(t, u, a, digits-1)
        for i in range(t, t+2*digits-2):
            u = step(i, 1, u, (get(CENTERS[i]),)*2)
        i = t+2*digits-2
        zero = (get(CENTERS[i]),)*2
        return step(i+1, 1, step(i, RADIX, prefix, zero), step(i, b, u, zero))

    def raw(t, u):
        return rem(u[0], get(CENTERS[t]))

    def row(a, b):
        u = step(6, 1, times(0, y_pair, b, 3), times(0, x_pair, a, 3)[::-1])
        if less(net, u[0], get(CENTERS[7])):
            u = u[::-1]
        assert raw(7, u).value == abs(b*y-a*x)
        return u

    # Pick a branch by continued fractions and check the tests identifying
    # a legal choice. Enumerating all CUT-sized choices would be infeasible.
    assert CUT == (2**80)**3
    p, q, r, s = rows(x, y, 2**80)
    w_pair, z_pair = row(p, q), row(r, s)
    w, z = raw(7, w_pair), raw(7, z_pair)
    assert not less(net, get(1), raw(13, times(7, w_pair, CUT, 3)))
    assert gcd(w.value, z.value) == gcd(x, y)
    if not w.value:
        return z, None

    @lru_cache(maxsize=None)
    def multiple(j):
        assert 0 <= j <= COPIES*SIZE
        return raw(21, times(7, w_pair, j, 7))

    residue = rem(z, multiple(TAG+1))
    i = residue.value//w.value
    assert 0 <= i <= TAG
    assert not less(net, residue, multiple(i))
    assert less(net, residue, multiple(i+1))

    @lru_cache(maxsize=None)
    def output(k, j):
        assert 1 <= k <= COPIES
        if j is None:
            a = times(7, z_pair, k, 7)
            b = times(7, w_pair, k*(TAG-i), 7)
            result = rem(raw(22, step(21, 1, a, b)), multiple(k*(TAG+1)))
            target = TAG*w.value+z.value % w.value
        else:
            assert 1 <= j <= SIZE
            result = multiple(k*j)
            target = j*w.value
        assert result.value == k*target
        return result

    return (w.value, z.value % w.value), output


def check_renewal():
    bits = SIZE.bit_length()+1
    seed = fibonacci_seed(bits, tail=2210)
    x, y = seed[:2]
    net = Circuit(x, y)

    @lru_cache(maxsize=None)
    def initial(j):
        if j is None:
            return net.initial(TAG, 1)
        assert 1 <= j <= SIZE
        return net.initial(j)

    # Three scaled copies realize the base, common center and offset one.
    (w, v), first = renew(net, initial, x, y)
    banks = {}
    for k in (1, 64, 65):
        pair, banks[k] = renew(net, lambda j, k=k: first(k, j), k*w, k*v)
        if k == 1:
            a, b = pair
        assert pair == (k*a, k*b)
    assert 0 < b < a and gcd(a, b) == gcd(x, y)
    assert a*CUT**2 <= x and gcd(a, b) == gcd(*seed[5][:2])
    rem = net.rem

    def offsets(j, h, val):
        def diff(r, s):
            return rem(banks[64](r+s, j), banks[64+val](s, j))
        return (rem(diff(3*h, 4*h), diff(2*h, 4*h+1)),
                rem(diff(3*h, 4*h+1), diff(2*h, 4*h)))

    results = []
    for j in (1, SIZE, None):
        unit = TAG*a+b if j is None else j*a
        for h in (48, 128):
            center = banks[64](h, j)
            for u, v in ((0, 0), (0, 1), (1, 0), (1, 1)):
                left, right = offsets(j, 3*h, u), offsets(j, 2*h, v)
                high = less(net, offsets(j, h, u)[0], offsets(j, h, v)[0])
                for sign in (0, 1):
                    add = rem(left[sign], right[1-sign])
                    sub = center if high else rem(left[sign], right[sign])
                    for wire, value in ((add, u+v), (sub, max(0, u-v))):
                        assert wire.value == (64*h+(-1)**sign*value)*unit
                        if not sign:
                            results.append(rem(wire, center))
                            assert results[-1].value == value*unit

    # Attach the second argument to a multiple of the first.
    for m in (1, 16, 339):
        def shift(k):
            return rem(banks[1](k, None), banks[1](k, TAG-16))
        low = rem(shift(m), banks[1](12*m, 1))
        high = rem(shift(m+1), banks[1](11*m+16, 1))
        results.append(rem(high, low))
        assert results[-1].value == m*a+b

    # Recreate every input from two consecutive Fibonacci integers.
    replay = net.replay(supply(list(net.inputs), bits, seed))
    assert all(replay(out.index) == out.value for out in results)
    print(f"Renewal checked two successive reductions from {len(net.inputs)} "
          f"generated entries and replayed {len(net.ops)} remainder calls, "
          f"including {len(results)} arithmetic outputs.")

    # Exact termination, both extreme intervals for the tag, and a
    # nontrivial common factor. Here z = x when y is 1 or 3.
    for x, y in ((25, 0), (41, 11), (TAG+1, 1), (3*TAG, 3)):
        net = Circuit(x, y)
        initial.cache_clear()
        pair, output = renew(net, initial, x, y)
        if output is None:
            assert x <= CUT
            out = pair
            assert out.value == gcd(x, y)
        else:
            assert x > CUT
            out = output(COPIES, None)
            assert out.value == COPIES*TAG*gcd(x, y)
        replay = net.replay([i*x+j*y for i, j in net.inputs])
        assert replay(out.index) == out.value


if __name__ == "__main__":
    check_floor()
    check_descent()
    check_transfer(0)
    check_transfer(1)
    check_renewal()

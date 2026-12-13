#!/usr/bin/env python3
"""Exact arithmetic tests accompanying paper/fixed-register-gcd.tex.

The first part records a list of two-operand remainders and replays it
from explicit initial forms. For the compact instance those forms are
themselves produced by remainders on two Fibonacci inputs. The remaining
tests check the higher-level calculations separately. Sizes are reduced
to keep the checks quick. The universal proof is in Lean.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import factorial, floor
from random import Random


@lru_cache(maxsize=None)
def fib(n):
    if n <= 2:
        return int(n > 0)
    a, b = fib(n // 2), fib(n // 2 + 1)
    return a * a + b * b if n % 2 else a * (2 * b - a)


@dataclass(frozen=True)
class Wire:
    index: int
    value: int


class Circuit:
    def __init__(self, x=1, y=0):
        self.x = x
        self.y = y
        self.inputs = {}
        self.ops = []

    def initial(self, k, l=0):
        key = (k, l)
        if key not in self.inputs:
            val = k * self.x + l * self.y
            assert val > 0 and k >= 0 and l >= 0
            self.inputs[key] = Wire(-len(self.inputs) - 1, val)
        return self.inputs[key]

    def rem(self, a, b):
        assert isinstance(a, Wire) and isinstance(b, Wire)
        assert b.value > 0
        self.ops.append((a.index, b.index))
        return Wire(len(self.ops) - 1, a.value % b.value)

    def replay(self, initial):
        assert len(initial) == len(self.inputs)
        values = []

        def read(j):
            return initial[-1 - j] if j < 0 else values[j]

        for i, j in self.ops:
            values.append(read(i) % read(j))
        return read


def fibonacci_seed(max_bits, tail=32):
    """A phi example of the initialization lemma with all multipliers 1."""
    steps = 2 * max_bits
    r = 2 * steps + 4 * max_bits + 12
    pivot = r + 5
    n = pivot + r + tail
    v = [fib(n), fib(n-1)]
    for _ in range(pivot + 2*steps):
        v.append(v[-2] % v[-1])
    a, b, c = [v[pivot-i] % v[pivot] for i in (r, r+2, r+4)]
    assert a < b < c < 2*a
    x, y = c % a, b % a
    assert x > y > 0
    return x, y, a, b, c, v, pivot


def supply(coefficients, max_bits, seed):
    x, y, a, b, c, v, pivot = seed
    assert all(0 <= u < 2**max_bits and 0 <= w < 2**max_bits
               for u, w in coefficients)
    # First add x+y to the list of shifts.  A simultaneous pass through
    # the bits uses two moves per position, doubling and then adding.
    A = v[pivot-1]
    shifts = [a % (A % a), c % (A % a), b % (A % a), c % (A % b)]
    sums = [shifts[0]] * len(coefficients)
    assert shifts[3] - shifts[0] == x+y
    for i in range(max_bits):
        digit = max_bits-1-i
        A = v[pivot+4*i+1]
        sums = [w % (A % w) for w in sums]
        shifts = [s % (A % shifts[0]) for s in shifts]
        A = v[pivot+4*i+3]
        divisors = [A % s for s in shifts]
        sums = [old % divisors[((u >> digit) & 1) + 2*((w >> digit) & 1)]
                for old, (u, w) in zip(sums, coefficients)]
        shifts = [s % divisors[0] for s in shifts]
        assert [s - shifts[0] for s in shifts] == [0, x, y, x+y]
    result = [u % shifts[0] for u in sums]
    assert result == [u*x+w*y for u, w in coefficients]
    return result

def table(values):
    """Construct actual coprime moduli and a CRT dividend."""
    stride = factorial(len(values))
    den = 1 << (16 if len(values) == 2 else 20)
    offset = stride + 1 - den % stride
    n, t = 1, 0
    for j, value in enumerate(values):
        m = den + offset + j*stride
        assert 64*(m-den) <= den and 65536*value <= den
        assert 16*(value+2)**2 <= den//16
        t += n * ((den//2 + value - t) * pow(n, -1, m) % m)
        n *= m
        assert t % m == den//2 + value
    return stride, den, offset, t


class Layer:
    """One stage step, from Fibonacci index 65 to index 1.

    Only clock values and explicit data inputs are allowed as leaves.
    Arithmetic on values in Python specifies choices and checks results.
    A written wire in the trace always has two earlier operands.
    """

    def __init__(self, net, bits, values):
        self.net, self.rem = net, net.rem
        self.B = B = 1 << bits
        self.stride, self.U, self.offset, self.T = table(values)
        self.values = values
        assert self.T <= B and B % self.U == 0
        self.r = self.U // 16
        self.K = (1 << 48)*B**24
        self.Z = self.K*net.x
        self.grids = [fib(j)*self.Z//2**24 for j in (578, 577, 514, 513)]
        self.E = self.grids[0]
        self.H = 2**24*self.E
        self.next_H = 2**24*self.grids[2]
        self.units = [65536*e//B**24 for e in self.grids]
        self.factors = {0, B, B**8, B**15, B**15+1, B**16, B**16+1,
                        fib(63), fib(64), fib(65), self.r, self.r+1}
        self.clock = {}

    def data(self, value):
        a, r = divmod(value, self.net.x)
        assert r == 0
        return self.net.initial(a)

    def pair(self, coeff):
        if coeff not in self.clock:
            u, v = [self.data(int(coeff*e)) for e in self.grids[:2]]
            assert u.value == coeff*self.E and v.value == coeff*self.grids[1]
            self.clock[coeff] = u, v
        return self.clock[coeff][0]

    def clean(self, b, m=0, a=0):
        assert m in self.factors and 0 <= a <= 2**26 and 1 <= b <= 2**26
        return self.pair(m*a+b)

    def clock_test(self):
        out = []
        for coeff, (a, b) in self.clock.items():
            for _ in range(64):
                a, b = b, self.rem(a, b)
            assert a.value == coeff*self.grids[2]
            assert b.value == coeff*self.grids[3]
            out += [a, b]
        return out

    def word(self, u):
        assert abs(u) <= self.B**2
        return [self.data(self.H + u*v) for v in self.units[:2]]

    def shift(self, a, src, dest, flip=False):
        assert abs(a.value - src*self.E) <= self.E
        if flip:
            return self.rem(self.clean(src+dest), a)
        return self.rem(a, self.clean(src-dest))

    def amp(self, a, src, m, b, flip=False):
        div = self.shift(a, src, 2*b, flip)
        out = self.rem(self.clean(b, m, 2*b), div)
        delta = a.value - src*self.E
        assert out.value == b*self.E + (m if flip else -m)*delta
        return out

    def move_out(self, a):
        mixed = self.data(2*self.E - self.next_H)
        return self.rem(a, mixed)

    def emit_raw(self, a, z):
        assert a.value == 32*self.E + z
        out = self.move_out(self.shift(a, 32, 2))
        assert out.value == self.next_H + z
        return [out]

    def emit_word(self, prepared, u):
        assert abs(u) <= self.B**2
        for a, scale in zip(prepared, self.units[:2]):
            assert a.value == 32*self.E + u*scale
        out = []
        for i, j, n in [(1, 0, 63), (0, 1, 65)]:
            x = self.amp(prepared[i], 32, fib(64), 5)
            y = self.amp(prepared[j], 32, fib(n), 3)
            z = self.move_out(self.rem(x, y))
            assert z.value == self.next_H + u*self.units[j+2]
            out.append(z)
        return out

    def probe(self, u, s, l, g, d, dz, z):
        p = floor(u/s)
        e = int(u/s-p > Fraction(1, 2))
        a = self.clean((2*e+1)*g, l, 4*g)
        b = self.clean((2*e+1)*g+64, l, 4*g)
        assert a.value // d.value == b.value // dz.value == l+e+p
        x = self.rem(self.rem(b, dz), self.rem(a, d))
        y = self.amp(z, 2**24, l+e, 96)
        out = self.rem(y, x)
        assert out.value == 32*self.E + p*(z.value - self.H)
        return out

    def read(self, u, s, z):
        x = self.word(u)[0]
        d = self.amp(x, 2**24, self.B**8, 65536)
        a = self.amp(x, 2**24, self.B**8, 196608)
        dz = self.rem(a, self.shift(z, 2**24, 131072, True))
        return self.probe(u, s, self.B**16//s, 16384, d, dz, z)

    def lookup(self, j):
        h = self.B**24*self.stride//self.U
        seed = (2*h+1)*self.U+self.offset
        addr = self.pair(Fraction(seed*65536, self.U))
        t = self.pair(Fraction(self.T*65536, self.U))
        v = self.shift(self.word(j)[0], 2**24, 131072, True)
        m = self.rem(addr, v)
        assert m.value*self.U == (self.U+self.offset+j*self.stride)*65536*self.E
        y = self.rem(t, m)
        d = self.shift(y, 32768, 4096, True)
        f = self.values[j]
        out = []
        for z in self.word(1):
            a = self.shift(y, 32768, 10240, True)
            b = self.shift(z, 2**24, 6144, True)
            out.append(self.probe(Fraction(f), 1, self.r, 1024, d, self.rem(a, b), z))
        return self.emit_word(out, f)

    def check(self):
        B = self.B
        out = []
        for s in (1, B):
            for u in (0, 1, B-1, B, B**2, B**2-1, Fraction(1, 4),
                      B+Fraction(1, 2), B+Fraction(3, 4), Fraction(3*B, 2)+1):
                u = Fraction(u)
                out += self.emit_word([self.read(u, s, z) for z in self.word(1)],
                                      floor(u/s))
        for m, u in [(0, -B**2), (B**2, 1), (B, -B), (7, Fraction(-5, 4))]:
            out += self.emit_word([self.read(Fraction(m), 1, z) for z in self.word(u)], m*u)
        for j in range(len(self.values)):
            out += self.lookup(j)
        # An independent input y in the raw position, including subtraction.
        x = self.data(self.H+self.net.x)
        y = self.net.initial(self.H//self.net.x, 1)
        for sign in (1, -1):
            z = self.rem(self.shift(x, 2**24, 96),
                         self.shift(y, 2**24, 64, sign == 1))
            out += self.emit_raw(z, self.net.x + sign*self.net.y)
        for m in (1, B, B**2):
            out += self.emit_raw(self.read(Fraction(m), 1, y), m*self.net.y)
        out += self.emit_raw(self.amp(y, 2**24, B, 32, True), B*self.net.y)
        return out + self.clock_test()


def physical_checks():
    size = 2050
    seed = fibonacci_seed(size)
    for bits, values in [(32, [0, 1]), (128, [3, 0, 9, 14, 1, 6])]:
        net = Circuit(*seed[:2]) if bits == 32 else Circuit(101, 19)
        out = Layer(net, bits, values).check()
        if bits == 32:
            initial = supply(list(net.inputs), size, seed)
            label = "two-input Fibonacci replay"
        else:
            initial = [a*net.x+b*net.y for a, b in net.inputs]
            label = "replay from prescribed forms"
        replay = net.replay(initial)
        assert all(replay(w.index) == w.value for w in out)
        print(f"{bits}-bit {label} checked {len(initial)} forms, "
              f"{len(net.ops)} layer calls and {len(out)} outputs.")



def bins(x, y, unit, d):
    """Address I for two coordinates with a common denominator."""
    assert unit <= x <= unit*d and 0 <= y <= unit*d*d
    a, b = d**8*x//unit, d**8*y//unit
    i = a*d**12+b
    assert 3*i+2 < 3*d**24
    assert divmod(i, d**12) == (a, b)
    return a, b


@lru_cache(maxsize=None)
def approximation(a, b, d):
    """A function of the cell alone, using a convergent at its lower corner."""
    assert 0 <= b <= a
    old_p, old_q, p, q = 0, 1, 1, 0
    x, y = b, a
    while y:
        k, r = divmod(x, y)
        if k*q+old_q > d**3:
            break
        old_p, p = p, k*p+old_p
        old_q, q = q, k*q+old_q
        x, y = y, r
    assert 0 <= p <= q <= d**3 and q > 0
    assert abs(b*q-a*p)*d**3 <= a
    return p, q


def divide(x, y, unit, d, h, v, limit):
    """Compute the residual of D^h y / x and accumulate the quotient times v."""
    r, u = y, 0
    for j in range(h+1):
        num = d*r if j else r
        a, b = bins(x, num, unit, d)
        # b/(a+1) is a lower bound for the ratio everywhere in this cell.
        q = b//(a+1)
        q += int((q+1)*x <= num)
        r = num-q*x
        assert 0 <= r < x and 0 <= q <= d**2
        u = d*u + q*v
        assert 0 <= u <= limit
    assert (u, r) == ((d**h*y//x)*v, d**h*y % x)
    return u, r


def shrink(x, y, d, count):
    """Integer numerators of normalized words, with common denominator x."""
    u, v = x, y
    left, right = (1, 0), (0, 1)
    scale = 1
    steps = rounds = 0
    while True:
        assert 0 < v < u <= x and x <= scale*u <= d*x
        a, b = bins(scale*u, scale*v, x, d)
        p, q = approximation(a, b, d)
        sign = 1 if q*v > p*u else -1
        w = sign*(q*v-p*u)
        row = tuple(sign*(q*j-p*i) for i, j in zip(left, right))
        assert w == row[0]*x+row[1]*y
        assert 0 < scale*w < x
        rounds += 1
        if scale*w*d**(count-steps) < x:
            assert row[1] != 0 and w*d**count < x
            assert 9*rounds+13*steps+13*(rounds-1) <= 40*(count+1)
            return rounds, steps
        h = 1
        while scale*w*d**h < x:
            h += 1
        assert steps+h <= count
        divisor = scale*w*d**h
        multiple, residual = divide(divisor, scale*u, x, d, h, w, u)
        scale *= d**h
        assert u-multiple == u % w and residual == scale*(u-multiple)
        quotient = multiple//w
        left, right = row, tuple(i-quotient*j for i, j in zip(left, row))
        u, v = w, u-multiple
        steps += h


def descent_checks():
    rng = Random(197)
    cases = rounds = digits = 0
    # The first case uses the full exponent 512n with n = 8.
    for bits, count, trials in [(4, 4096, 1), (4, 64, 10), (5, 48, 8), (12, 17, 7)]:
        length = 2*bits*count+160
        for j in range(trials):
            if j == 0:
                x, y = fib(2*length), fib(2*length-1)
            else:
                x = rng.getrandbits(length) | 1 << length
                y = rng.randrange(1, x)
            r, s = shrink(x, y, 1 << bits, count)
            cases += 1
            rounds += r
            digits += s
    print(f"Descent checked {cases} pairs, {rounds} short combinations "
          f"and {digits} normalization steps.")


def window(a, z):
    r = a % z
    return 0 if z <= 4*r <= 3*z else z//2


def reader(x, w, d, n):
    """Use both displaced divisors for all 128 positions, then decode."""
    a, B = d**n, d**(8*n)
    k, J = a**4*B**127, B**128
    # A shortened clock suffices for these local identities.
    nu = fib(36)
    head, H, Z = nu*k*w, nu*J*w, J*w
    assert 64*head <= Z and 2048*nu*B**127 <= k
    assert x > w*B**64
    bar = (x+window(x, Z)) % Z
    L = 1024*H
    sample_shifts = digit_corrections = 0
    total = 0
    for j in range(128):
        u = B**j*x
        shift = window(u, Z)
        t = (u+shift) % Z
        assert Z <= 4*t <= 3*Z
        q = B*Z//t
        assert B <= q <= 5*B
        # The supplied dividends are alpha*x+beta*w with bounded coefficients.
        alpha = 1024*nu*B**j
        beta = 512*nu*J if shift else 0
        assert 2*alpha <= k and beta <= B**156
        v = (alpha*x+beta*w) % L
        assert v*Z == t*L
        phase = int(B*L-q*v < L//16)
        sample_shifts += phase
        dividend = (1024*B+128*phase)*H
        for f in (fib(36), fib(35)):
            delta = f*(J//(256*B**24))*w
            vz = (alpha*x+beta*w+delta) % L
            assert vz == v+delta
            assert dividend//v == (dividend-H)//vz == q
            encoded = (dividend % v) % ((dividend-H) % vz)
            assert encoded == H+q*delta
        recip, _ = divide(q, B, B, d, 8*n, 1, B)
        # Choose one of the allowed corrections and undo the half-shift.
        extra = recip-B*t//Z
        assert extra in (0, 1)
        digit_corrections += extra
        correction = 0
        if j > 0 and shift:
            correction = -B//2 if 4*(u % Z) < Z else B//2
        digit = recip-extra+correction
        assert digit == B*(B**j*bar % Z)//Z
        total = B*total + digit*w
        assert total <= Z
    assert total == (bar//w)*w
    net = total-head
    assert 0 < head+x % w < net
    assert bar % net == head+x % w
    return sample_shifts, digit_corrections


def reader_checks():
    d, n, w = 16, 8, 37
    z = d**(8*n*128)*w
    rng = Random(43)
    tests = [0, 1, z//4-1, z//4, z//4+1, z//2, 3*z//4, 3*z//4+1, z-1,
             rng.randrange(z)]
    shifts = corrections = 0
    for i, v in enumerate(tests):
        x = (2**(3+i*101)+1)*z+v
        s, c = reader(x, w, d, n)
        shifts += s
        corrections += c
    assert 0 < shifts < 128*len(tests) and 0 < corrections < 128*len(tests)
    print(f"Reader checked {128*len(tests)} digit positions, {shifts} "
          f"shifted dividends and {corrections} reciprocal corrections.")


if __name__ == "__main__":
    physical_checks()
    descent_checks()
    reader_checks()

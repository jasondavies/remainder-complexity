#!/usr/bin/env python3
"""Exact checks of the substitutions and size estimates in three-recent-values.md."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod


def check_backward(values, slopes, peaks, calls, counts):
    # Result i has the same index in values, slopes, peaks and calls.
    # All values here are in integer units, so peaks are P/a.
    end = len(values)
    paid = Fraction(1)
    while (w := min(values[:end])) < values[1]:
        h = values.index(w)
        coeff = Counter({h: 1})
        norm_limit = Fraction(2)
        for i in range(h, 1, -1):
            x, y, retained, scale, growth = calls[i]
            assert set(coeff) <= {*retained, i}
            m = min(values[:i])
            peak = peaks[i-1]
            norm = sum(map(abs, coeff.values()))
            alpha = coeff.pop(i, 0)
            extended = peak*m > abs(slopes[h])
            if extended:
                weighted = sum(abs(c)*values[v] for v, c in coeff.items())
                assert weighted <= (1+2*norm)*scale*values[y]
                assert abs(alpha*slopes[i]) <= 2*(1+norm)*peak*scale*values[y]
            coeff[x] += alpha
            coeff[y] -= alpha*(values[x] // values[y])
            coeff = Counter({v: c for v, c in coeff.items() if c})
            assert sum(c*values[v] for v, c in coeff.items()) == w
            assert sum(c*slopes[v] for v, c in coeff.items()) == slopes[h]
            if extended:
                norm_limit *= growth
                assert 1 + sum(map(abs, coeff.values())) <= (1+norm)*growth
                counts["backward substitutions"] += 1
                counts["nonzero result coefficients"] += alpha != 0
                continue
            # At the insertion point the divisor coefficient is free.
            q = -coeff.pop(y, 0)
            assert sum(map(abs, coeff.values())) <= norm_limit
            dividend = sum(c*values[v] for v, c in coeff.items())
            assert divmod(dividend, values[y]) == (q, w)
            base = max(peak, Fraction(abs(slopes[h]), values[y]))
            gain = Fraction(abs(slopes[h]), w) / base
            assert gain*w >= m
            paid *= gain
            counts["insertions"] += 1
            end = i
            break
        else:
            raise AssertionError("no insertion point")
    assert paid*min(values) >= values[1]


def check_grid(a, width, depth, recent, counts):
    def walk(values, slopes, peaks, calls, live, product):
        i = len(values)
        if i == depth+2:
            return
        for x, y in combinations(live, 2):
            if values[x] < values[y]:
                x, y = y, x
            q, z = divmod(values[x], values[y])
            if not z or (recent and z >= values[-1]):
                continue
            d = slopes[x] - q*slopes[y]
            assert d and (z-d*values[1]) % a == 0
            peak = max(peaks[-1], Fraction(abs(d), z))
            forward = max(1, Fraction(abs(d), values[y])/peaks[-1])
            assert forward <= 2*q+1
            if recent:
                choices = (live[-2:],)
                assert (product*q)*values[-1]**2 <= a*a
                counts["decreasing prefixes using last three"] += 1
            else:
                choices = combinations(live, min(len(live), width-1))
            for retained in choices:
                sizes = sorted((values[v] for v in retained), reverse=True)
                second = sizes[1] if len(sizes) >= 2 else 0
                scale = max(Fraction(1), Fraction(second, values[y]))
                assert not recent or scale == 1
                growth = 8*q*scale/forward
                counts["prefixes"] += 1
                counts["two survivors above divisor"] += scale > 1
                args = (values+(z,), slopes+(d,), peaks+(peak,),
                        calls+((x, y, retained, scale, growth),))
                if z < min(values):
                    check_backward(*args, counts)
                walk(*args, retained+(i,), product*q)

    for b in range(1, a):
        walk((a, b), (0, 1), (0, Fraction(1, b)), (None, None), (0, 1), 1)


def check_old_dividend(n):
    def triangle(i):
        return i*(i+1)//2
    a = 1 << triangle(n)
    b = sum((-1)**(i-1)*(a >> triangle(i)) for i in range(1, n+1))
    quotients = []
    for i in range(1, n+1):
        q, b = divmod(a, b)
        assert q == 1 << i and (b > 0) == (i < n)
        quotients.append(q)
    assert prod(quotients[:-1]) == 1 << triangle(n-1)


if __name__ == "__main__":
    counts = Counter()
    for a in range(2, 101):
        check_grid(a, 3, 8, True, counts)
    for a in range(2, 26):
        for width in (2, 3, 4):
            check_grid(a, width, 4, False, counts)
    for n in range(2, 101):
        check_old_dividend(n)
        counts["old dividend examples"] += 1
    for label, value in sorted(counts.items()):
        print(f"{label}: {value}")

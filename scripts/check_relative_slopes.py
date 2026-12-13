#!/usr/bin/env python3
"""Finite checks for paper/remainder-lower-bound.md. No floating point arithmetic."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations


def bin_lower(value):
    """Largest power of two at most value, for a rational value >= 1."""
    return 1 << (int(value).bit_length() - 1)


def check_grid(a, budget, counts):
    # Integer values represent a times the normalized forms. The signed slopes
    # multiply b in the unnormalized representations. Enumerate all productive
    # operand choices, including branches that do not make a new minimum.
    bins = defaultdict(set)
    for b in range(1, a):
        def walk(values, slopes, peak, scheme, quotients, dominant):
            if scheme and values[-1] < min(values[:-1]):
                check_projection(values, slopes, scheme, counts)
            if len(scheme) == budget:
                return
            for i, j in combinations(range(len(values)), 2):
                if values[i] < values[j]:
                    i, j = j, i
                q, z = divmod(values[i], values[j])
                if not z:
                    continue
                new_scheme = scheme + ((i, j),)
                d = slopes[i] - q * slopes[j]
                assert d != 0 and (z - d * b) % a == 0
                scale = max(peak, Fraction(a * abs(d), values[j]))
                h = bin_lower(scale)
                bins[new_scheme, h, 2*h*b // a, quotients].add(q)
                counts["productive prefixes"] += 1
                # Section 2. A result dominating every older relative slope
                # cannot lose more than half its contribution on the next use.
                if dominant and len(values)-1 in (i, j):
                    assert 2*a*abs(d) >= peak*values[j]
                    role = "dividend" if i == len(values)-1 else "divisor"
                    counts["dominant " + role] += 1
                freq = Fraction(a*abs(d), z)
                walk(values + (z,), slopes + (d,), max(peak, freq),
                     new_scheme, quotients + (q,), freq > 4*peak)

        walk((a, b), (0, 1), Fraction(a, b), (), (), False)
    for choices in bins.values():
        assert max(choices) - min(choices) <= 4
        counts["quotient groups"] += 1
        counts["groups with multiple quotients"] += len(choices) > 1


def check_projection(values, slopes, scheme, counts, combine=True):
    """Section 6, including the choice of all inserted steps for one prefix."""
    # Full storage. A batch is indexed by the first and last result positions.
    batches = []
    for end, (_, divisor) in enumerate(scheme, start=2):
        if combine and batches and batches[-1][2] == divisor:
            start, _, _ = batches.pop()
            # A new residue is below the common divisor, so no other
            # productive dividend in this batch can depend on it.
            assert scheme[end-2][0] < start
        else:
            start = end
        batches.append((start, end, divisor))
    a, b = values[:2]
    target = min(values)
    gain = Fraction(1)
    end = len(values)
    while (w := min(values[:end])) < b:
        h = values.index(w)
        d = abs(slopes[h])
        coeffs = [0]*end
        coeffs[h] = 1
        for first, last, y in reversed(batches):
            if first > h:
                continue
            m = min(values[:first])
            max_d = max(map(abs, slopes[:first]))
            norm = sum(map(abs, coeffs))
            top = multiple = 0
            for i in range(first, last+1):
                x = scheme[i-2][0]
                q = values[x] // values[y]
                top = max(top, q)
                coeffs[x] += coeffs[i]
                multiple += coeffs[i]*q
            coeffs = coeffs[:first]
            if max_d <= d:
                assert sum(map(abs, coeffs)) <= norm
                x = sum(c*v for c, v in zip(coeffs, values))
                assert divmod(x, values[y]) == (multiple, w)
                assert sum(c*s for c, s in zip(coeffs, slopes)) - multiple*slopes[y] == slopes[h]
                peak = max(Fraction(a*abs(slopes[i]), values[i]) for i in range(first))
                scale = max(peak, Fraction(a*d, values[y]))
                ratio = Fraction(a*d, w)/scale
                assert ratio*w >= m
                gain *= ratio
                counts["inserted steps"] += 1
                counts["nonpositive inserted quotients"] += multiple <= 0
                end = first
                break
            coeffs[y] -= multiple
            cost = 1 + min(top, Fraction(max_d, abs(slopes[y])))
            assert 1 + sum(map(abs, coeffs)) <= (1+norm)*cost
            counts["eliminated batches"] += 1
            counts["eliminated shared batches"] += first < last
        else:
            raise AssertionError("missing initial batch")
    assert gain*target >= b


def check_recurrence(budget, counts):
    # Normalize A to 1. Test both rows of (3) at every node. For (4),
    # p + r*l + 72*lambda^(r+2) <= 84*lambda^(n+r+2).
    # Separate the n-th and (r+2)-nd roots using rational lower bounds.
    scale = 10**10
    low = 12011244339
    assert 2*low**5 <= 5*scale**5 < 2*(low+1)**5
    root = Fraction(low, scale)
    # Scale by 2**budget so that halving is exact along every path.
    unit = 1 << budget
    caps = [[int(unit*(84*root**n-72)*root**(r+2)) for r in range(budget+2)]
            for n in range(budget+1)]

    def visit(n, p, l, u):
        assert 0 <= l <= u and 2*u <= p+8*unit
        for r in range(budget+1):
            assert p + r*l <= caps[n][r]
            assert p + r*u <= caps[n][r+1]
        counts["recurrence states"] += 1
        if n < budget:
            assert p % 2 == 0
            visit(n+1, p+4*unit, u, p//2+5*unit)
            visit(n+1, p+l+4*unit, l+unit, u+2*unit)
    visit(0, unit, unit, 4*unit)


def check_subdivision(limit, scheme, counts):
    # Section 5. Work on a subgrid of denominator limit**4, so that the
    # stopping threshold is integral. Keep the full prior quotient tuple.
    a = limit**4
    parents = defaultdict(list)
    for b in range(1, a, a // 4096 + 1):
        values, slopes, history = [a, b], [0, 1], ()
        peak = Fraction(a, b)
        for i, j in scheme:
            if peak >= limit:
                break
            q, z = divmod(values[i], values[j])
            if not q or not z:
                break
            d = slopes[i] - q*slopes[j]
            scale = max(peak, Fraction(a*abs(d), values[j]))
            h = bin_lower(peak)
            peak = max(peak, Fraction(a*abs(d), z))
            child = bin_lower(min(peak, limit))
            parents[history, h, 4*h*b // a].append((b, scale, q, child))
            values.append(z)
            slopes.append(d)
            history += (q,)
    for (_, h, index), rows in parents.items():
        low = min(row[1] for row in rows)
        choices, children = defaultdict(set), defaultdict(set)
        for b, scale, q, child in rows:
            assert h <= low <= scale <= 16*low
            if low > limit:
                assert child == bin_lower(limit)
                continue
            assert 2*child >= low
            piece = int(32*low*(Fraction(b, a) - Fraction(index, 4*h)))
            choices[piece].add(q)
            children[piece, q, child].add(4*child*b // a)
        assert len(choices)*h <= 9*low
        assert all(len(group) <= 5 for group in choices.values())
        assert all(len(group) <= 6 for group in children.values())
        counts["subdivision parents"] += 1


def check_cancellations(counts):
    for j in (1, 2, 17, 10**6, 10**30):
        values = [20*j+14, 4*j+3]
        slopes = [0, 1]
        scheme = ((0, 1), (0, 2), (1, 3), (2, 3), (4, 5))
        for x, y in scheme:
            q, z = divmod(values[x], values[y])
            values.append(z)
            slopes.append(slopes[x] - q*slopes[y])
        assert values[2:] == [4*j+2, 4, 3, 2, 1]
        assert slopes[2:] == [-4, 20, 1-20*j, -4-20*j, 5]
        check_projection(values, slopes, scheme, counts)
        check_projection(values, slopes, scheme, counts, combine=False)
        counts["cancellation witnesses"] += 1

        # Distinct denominators in the last example of Section 6.
        values = [100*j+35, 20*j+8]
        slopes = [0, 1]
        scheme = ((0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (5, 6), (6, 7))
        for x, y in scheme:
            q, z = divmod(values[x], values[y])
            values.append(z)
            slopes.append(slopes[x] - q*slopes[y])
        assert values[2:] == [20*j+3, 20, 5, 8, 3, 2, 1]
        assert slopes[4:6] == [5, 1-20*j]
        check_projection(values, slopes, scheme, counts)
        counts["distinct divisor witnesses"] += 1


def main():
    counts = Counter()
    for a in (41, 97, 144, 233, 256):
        check_grid(a, 4, counts)
    for scheme in (
        tuple((i, i+1) for i in range(8)),
        tuple((0, i+1) for i in range(8)),
        ((0, 1), (0, 2), (1, 3), (2, 3), (4, 5)),
    ):
        check_subdivision(256, scheme, counts)
    check_recurrence(16, counts)
    check_cancellations(counts)
    assert counts["dominant divisor"] and counts["dominant dividend"]
    assert counts["eliminated shared batches"] and counts["nonpositive inserted quotients"]
    for label, count in sorted(counts.items()):
        print(f"{label}: {count}")


if __name__ == "__main__":
    main()

"""Finite check of the Euclidean-prefix lemma (Lean: ShortGCD.prefix_class_card_le_three).

For every coprime pair with 3 <= a < A and 1 <= b < a, every prefix length h >= 1,
and up to the requested number of consecutive moduli above 2a / r_h (with
m < 4a), check that each residue class modulo m contains at most three of
r_0, ..., r_h. Any failure produces a nonzero exit status and a counterexample.
It also counts the instances with a class of exactly three values, showing that
the bound is attained, and, as a control, the instances with a class of four or
more values when the hypothesis is dropped.

    python3 scripts/check_prefix_lemma.py [A] [moduli per prefix]
"""

import sys
from collections import Counter
from math import gcd


def remainders(a, b):
    rs = [a, b]
    while rs[-1]:
        rs.append(rs[-2] % rs[-1])
    rs.pop()
    return rs


def largest_class(rs, h, m):
    return max(Counter(r % m for r in rs[:h + 1]).values())


def divisor_masks(limit):
    # Bit m is set in masks[d] exactly when m >= 2 divides d, for d > 0.
    masks = [0] * limit
    for m in range(2, limit):
        bit = 1 << m
        for d in range(m, limit, m):
            masks[d] |= bit
    return masks


def collision_masks(rs, masks):
    """Yield the sets of moduli with collisions of at least 3 and at least 4."""
    three = four = 0
    for h in range(1, len(rs)):
        # Adding r_h can only create new large classes in its own class.
        # For each m, the bit counters record whether at least one, two
        # or three earlier values agree with r_h modulo m. The previous
        # prefixes are retained in three and four.
        r = rs[h]
        one = two = 0
        for x in rs[:h]:
            same = masks[x - r]
            four |= two & same
            two |= one & same
            one |= same
        three |= two
        yield h, three, four


def compare_directly(rs, h, three, four):
    # A separate scalar implementation cross-checks all possible collisions
    # on small inputs. No modulus larger than a can divide any difference.
    for m in range(2, rs[0] + 2):
        size = largest_class(rs, h, m)
        if bool(three & (1 << m)) != (size >= 3) or bool(four & (1 << m)) != (size >= 4):
            raise RuntimeError(f"Bit masks disagree with direct check at {rs[:h+1]}, m={m}")


def main(limit=1500, width=60, control_limit=400):
    if width < 0:
        raise SystemExit("The width must be nonnegative.")
    checked = failures = attained = violations = 0
    first_failure = None
    masks = divisor_masks(max(limit, control_limit))
    for a in range(3, len(masks)):
        for b in range(1, a):
            if gcd(a, b) != 1:
                continue
            rs = remainders(a, b)
            for h, three, four in collision_masks(rs, masks):
                if a < 65:
                    compare_directly(rs, h, three, four)
                lo = 2 * a // rs[h] + 1
                if a < control_limit:
                    violations += (four & ((1 << lo) - 1)).bit_count()
                if a >= limit:
                    continue
                count = min(width, 4 * a - lo)
                checked += count
                if not three or lo >= a:
                    continue
                window = (1 << count) - 1
                bad = (four >> lo) & window
                attained += ((three >> lo) & window).bit_count() - bad.bit_count()
                if bad:
                    failures += bad.bit_count()
                    if first_failure is None:
                        m = lo + (bad & -bad).bit_length() - 1
                        first_failure = (a, b, h, m)
    print(f"instances checked: {checked}, failures: {failures}, "
          f"instances with a class of three: {attained}")
    if failures:
        raise SystemExit(f"Prefix lemma failed. First counterexample (a, b, h, m): {first_failure}")
    print(f"control (hypothesis dropped, a < {control_limit}): "
          f"{violations} instances with a class of four or more")


if __name__ == "__main__":
    main(*map(int, sys.argv[1:3]))

#!/usr/bin/env python3
"""Replay the deterministic Euclidean search using only remainders on data.

The counters in the search are ordinary Python loop indices. The proof
explains how to implement them with Euclidean heads. Only the *audit* reads
continued fraction digits, logarithms or large products. The test does not
execute the seeded arithmetic engine.
"""

from itertools import product
from math import gcd
from random import Random


def span(h):
    return (1 << h) - 8


def step(pair):
    a, b = pair
    assert b > 0
    return b, a % b


def advance(pair, distance):
    for _ in range(distance):
        pair = step(pair)
    return pair


def choose(pair, m):
    """The actual decision uses the last zero test alone."""
    saved = advance(pair, m + 2)
    head = saved
    value = pair[0] % head[0]
    for _ in range(m + 6):
        head = step(head)
        value %= head[0]
    if value == 0:
        return pair, 0
    return saved, m + 2


def search(pair, height, last):
    """Visit the paths from left to right, saving one head per level
    only for the audit. Actual trials use one level at a time.
    """
    current = pair
    for h in range(height, last - 1, -1):
        selected = current
        index = (1 << (height + 1)) - (1 << (h + 1))
        for r in range(h, last - 1, -1):
            # The trial at the selected first position gets this budget.
            budget = 1 << (h - r)
            yield h, r, index, selected, budget
            if r > last:
                selected, offset = choose(selected, span(r - 1))
                index += offset
        current = advance(current, 1 << h)


def from_digits(digits, scale=1):
    """Prescribe the positive Euclidean path including the exact division."""
    assert digits[-1] >= 2
    a, b = scale, 0
    result = [a, b]
    for digit in reversed(digits):
        a, b = digit * a + b, a
        result.append(a)
    return result[::-1]


def audit_choice(values, i, m):
    j = i + m + 2
    k = i + 2 * m + 8
    g = gcd(values[i], values[i + 1])
    child, move = choose(tuple(values[i : i + 2]), m)

    # Independently track the alternating coefficient. Negative floor
    # division is mathematical floor, including at exact multiples.
    u, v = 1, 0
    for t in range(i, j - 1):
        q = values[t] // values[t + 1]
        u, v = q * u + v, u
    assert values[i] == u * values[j - 1] + v * values[j]
    assert 0 <= v <= u
    coeff = u
    z = values[i]
    for t in range(j, k + 1):
        z %= values[t]
        assert z == coeff * values[t + 1] % values[t]
        if (t - j) % 2 == 0:
            assert 0 <= coeff <= u
            assert abs(coeff * values[j] - u * values[t]) < 2 * values[j]
        if t < k:
            coeff = -(coeff * values[t + 1] // values[t])
    assert move == (0 if z == 0 else m + 2)
    assert tuple(values[i + move : i + move + 2]) == child
    if z:
        assert values[j] * values[j - 1] <= values[i] * values[j + m]
    elif values[i] * g < values[k] ** 2:
        assert coeff == 0
        assert values[i] * values[k] <= 4 * values[j - 1] * values[j]
    if values[i] * g < values[k] ** 2:
        assert values[i + move] ** 2 * values[k] <= (
            4 * values[i] * values[i + move + m] ** 2
        )
    return move, (z == 0 and coeff != 0)


def audit_search(values, height, last=5):
    pair = tuple(values[:2])
    g = gcd(*pair)
    limit = 1 << (height + 1)
    assert values[2 * limit + 1] > 0
    # Minimal integral p with a/g <= 2^(p*2^height).
    p = ((values[0] // g - 1).bit_length() + (1 << height) - 1) >> height
    safe = None
    count = trials = 0
    for h, r, i, selected, budget in search(pair, height, last):
        count += 1
        trials += budget
        assert tuple(values[i : i + 2]) == selected
        start = limit - (1 << (h + 1))
        end = start + span(h)
        assert start <= i and i + span(r) <= end
        if r == h and safe is None:
            assert values[start] <= g << (p << h)
            if g * values[start] < values[end] ** 2:
                safe = h
        if h == safe:
            assert values[i] <= values[i + span(r)] << ((p << r) + 2)
        if r > last:
            audit_choice(values, i, span(r - 1))
    for low in range(last, height + 1):
        if p << low < 1 << height:
            assert safe is not None and low <= safe
    assert trials <= limit
    return count, safe


def aliases(height, number):
    """Force false zeroes on the first 'number' outer paths.

    Tuning an earlier digit makes its continuant divisible by the
    future reduced numerator. The first greedy remainder then vanishes.
    Only the proof of the search, never a test in the program, uses safety.
    """
    digits = [1] * (4 * (1 << height) + 8) + [2]
    for h in range(height - number + 1, height + 1):
        i = (1 << (height + 1)) - (1 << (h + 1))
        m = span(h - 1)
        j = i + m + 2
        # Make the first digit carry most of the increase. The other
        # digits make the denominator of the congruence invertible.
        tail = from_digits(digits[j:])
        modulus = tail[0]
        A, B = 1, 0
        for t in range(j - 2, i, -1):
            A, B = A * digits[t] + B, A
        # The consecutive continuants are coprime. Changing the
        # second digit by d replaces A with A+d*B. For every prime
        # divisor of the modulus we can avoid its one forbidden class.
        while gcd(A, modulus) != 1:
            digits[i + 1] += 1
            A += B
        digits[i] = (-B * pow(A, -1, modulus)) % modulus + 16 * modulus
    return from_digits(digits)


def paper_examples():
    for a, expect, offset in (
        (2178309, [271443, 75025, 75025, 0, 0, 0, 0, 0, 0], 0),
        (15640999, [68260, 68260, 68260, 68260, 21892, 21892, 4181, 4181, 4181], 4)
    ):
        pair = a, 1346269
        values = [advance(pair, i)[0] for i in range(14)]
        assert values[4] == 317811 and values[12] == 6765
        assert values[0] * gcd(*pair) < values[12] ** 2
        z = a
        for i, expected in enumerate(expect, 4):
            z %= values[i]
            assert z == expected
        assert audit_choice(values, 0, 2) == (offset, False)
    print("Verified both safe interval examples, including all scan values.")


def main():
    paper_examples()
    rng = Random(20261212)
    counts = [0, 0]
    for digits in product(range(1, 4), repeat=9):
        m = 2
        values = from_digits(list(digits) + [1, 1, 1, 1, 2], 7)
        move, _ = audit_choice(values, 0, m)
        counts[bool(move)] += 1
    print(f"short comparisons: {sum(counts)} ({counts[0]} left, {counts[1]} right)")
    assert all(counts)

    total = extended = cases = 0
    for height in range(5, 10):
        length = (4 << height) + 8
        for sample in range(9):
            if not sample:
                digits = [1] * length
            elif sample % 3 == 1:
                digits = [rng.randint(1, 6) for _ in range(length)]
                for j in range(5, height + 1):
                    digits[(1 << j) - 8] = 1 << rng.randint(80, 1200)
            elif sample % 3 == 2:
                digits = [1 << rng.randrange(0, 15) for _ in range(length)]
            else:
                digits = [rng.choice([1, 2, 1, 1, 3]) for _ in range(length)]
            values = from_digits(digits + [2], 1 if sample % 2 else 37)
            levels, _ = audit_search(values, height)
            total += levels
            extended += audit_search(values, height, 4)[0]
            cases += 1
    print(f"Checked {cases} outer searches through level 5 ({total} intervals) "
          f"and through level 4 ({extended} intervals).")

    height = 8
    for number in (1, 2, 3):
        values = aliases(height, number)
        for h in range(height, height - number, -1):
            i = (1 << (height + 1)) - (1 << (h + 1))
            move, alias = audit_choice(values, i, span(h - 1))
            assert move == 0 and alias
            assert values[i] * values[i + span(h)] > 4 * values[i + span(h - 1)] ** 2
        _, safe = audit_search(values, height)
        assert safe == audit_search(values, height, 4)[1] == height - number
        print(f"forced false zeroes: {number}, first reliable outer level: {safe}")


if __name__ == "__main__":
    main()

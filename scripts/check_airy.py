#!/usr/bin/env python3
"""Check the formal Taylor expansion in paper/shared-subtrees.tex.

Requires SymPy.  Arithmetic in the small parameter d is truncated
after degree four.  A and B are the value and derivative of the scaled Airy
function at x.  This checks algebra, not bounds on analytic remainders.
"""

from math import factorial

from sympy import Symbol, diff, expand, simplify, symbols


d = Symbol("d")
m, x, v, A, B = symbols("m x v A B")
k = m+1
b = (7*m+1)/6
G = -((m+3)*x**2/2+(m-1)*v*x)/(3*m)
K = G**2/2+(9*m+2)*x/(6*m)


def trunc(poly):
    """Project a polynomial in d to degrees 0 through 4."""
    return sum(c*d**j for (j,), c in poly.as_poly(d).terms() if j <= 4)


def dx(y):
    return diff(y, x) + diff(y, A)*B + diff(y, B)*2*(x+v)*A/m


def shifted(step):
    # The previous time has scale d' = d/(1-d^3)^(1/3).
    dp = d + d**4/3
    z = (x + step*d)*(1+d**3/3)
    power = 1
    derivative = A
    value = A
    for r in range(1, 5):
        derivative = dx(derivative)
        power = trunc(power*(z-x))
        value += derivative*power/factorial(r)
    multiplier = 1+dp*trunc(G.subs(x, z))+dp**2*trunc(K.subs(x, z))
    return trunc(trunc(multiplier)*value)


def main():
    # w = m - k*(x-k*d)*d^2/(1+(x-d)*d^2/m).
    w = m-k*(x-k*d)*d**2*(1-(x-d)*d**2/m)
    exponent = v*d**2 + b*d**3
    amplitude = trunc(1+exponent+exponent**2/2)
    profile = (1+d*G+d**2*K)*A
    residual = trunc((trunc(w)*shifted(-1)+shifted(m))/k - amplitude*profile)
    poly = (-2*m**2*(x+v)**2 - 2*m*(3*x+v)**2
            - 2*v**2 + 4*v*x + 3*x**2)/(18*m)
    for j in range(5):
        coefficient = simplify(expand(residual).coeff(d, j))
        expected = poly*A if j == 4 else 0
        assert simplify(coefficient-expected) == 0
        print(f"Order {j} agrees with " + ("zero." if j < 4 else "the predicted Airy polynomial."))


if __name__ == "__main__":
    main()

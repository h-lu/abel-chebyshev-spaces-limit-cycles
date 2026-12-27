"""Small exact dense polynomial operations, in increasing degree order."""

from fractions import Fraction as Q
from math import comb


def add(*polynomials):
    values = [Q(0)] * max(map(len, polynomials))
    for poly in polynomials:
        for i, value in enumerate(poly):
            values[i] += value
    return values


def scale(poly, factor):
    return [Q(factor) * x for x in poly]


def mult(*polynomials):
    result = [Q(1)]
    for poly in polynomials:
        values = [Q(0)] * (len(result) + len(poly) - 1)
        for i, x in enumerate(result):
            for j, y in enumerate(poly):
                values[i+j] += x*y
        result = values
    return result


def compose(outer, inner):
    result = [outer[-1]]
    for x in reversed(outer[:-1]):
        result = add([x], mult(result, inner))
    return result


def diff(poly):
    return [i*x for i, x in enumerate(poly) if i > 0] or [Q(0)]


def norm(poly):
    return sum(map(abs, poly))


def integral(poly):
    """Definite integral on [-1,1]."""
    return sum(Q(2*x, i+1) for i, x in enumerate(poly) if i % 2 == 0)


def eval_at(poly, x):
    value = Q(0)
    for coeff in reversed(poly):
        value = value*x + coeff
    return value


def bernstein(poly, a, b):
    """Exact Bernstein coefficients of a polynomial restricted to [a,b]."""
    f = compose(poly, [a, b-a])
    n = len(f) - 1
    return [sum(Q(comb(k, j), comb(n, j))*f[j] for j in range(k+1))
            for k in range(n+1)]


def verify(test, message):
    if not test:
        raise ArithmeticError(message)

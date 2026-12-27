"""Exact consistency tests for the two escape coordinates, the seed, and paths.

The finite series and ordered integrals check the formulas, without
replacing the all-orders and compactness arguments in Sections 4, 5 and 12.
No external packages are used here.
"""

from dataclasses import dataclass
from functools import cache
from itertools import product
from math import comb, factorial, prod

from rational import Q, add, eval_at, mult, scale, verify


@dataclass(frozen=True)
class Radical:
    """u + v sqrt(2) with rational coordinates."""
    u: Q = Q(0)
    v: Q = Q(0)

    @staticmethod
    def lift(x):
        return x if isinstance(x, Radical) else Radical(Q(x))

    def __bool__(self):
        return bool(self.u or self.v)

    def __add__(self, other):
        a = self.lift(other)
        return Radical(self.u+a.u, self.v+a.v)

    __radd__ = __add__

    def __neg__(self):
        return Radical(-self.u, -self.v)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        a = self.lift(other)
        return Radical(self.u*a.u+2*self.v*a.v, self.u*a.v+self.v*a.u)

    __rmul__ = __mul__

    def __truediv__(self, other):
        a = self.lift(other)
        norm = a.u*a.u-2*a.v*a.v
        return self * Radical(a.u/norm, -a.v/norm)

    def __rtruediv__(self, other):
        return self.lift(other)/self


def falling(a, n):
    return prod(a-j for j in range(n))


def power_series(unit, exponent, n):
    """Coefficients of P=unit^exponent via unit*P'=exponent*P*unit'."""
    verify(unit[0] == Radical(Q(1)), "unit constant")
    values = [unit[0]]
    for k in range(1, n+1):
        values.append(sum(((1+exponent)*i-k)*unit[i]*values[k-i]
                          for i in range(1, min(k+1, len(unit))))/k)
    return values


def escape_series(n):
    # With the constant C scaled out, U=R/C, z=zeta/C^(1+q).
    # U=1+z U^(-q). The second coordinate solves H-H^(-q)=C*tau.
    sqrt2 = Radical(Q(0), Q(1))
    q1, q2 = sqrt2/2, sqrt2
    verify((1+q2)/(1+q1) == sqrt2, "two characteristic powers")
    signed = []
    for q in (q1, q2):
        u = [Radical(Q(1))]
        h = [Radical(Q(1))]
        for j in range(1, n+1):
            u.append(power_series(u, -q, j-1)[j-1])
            h.append((int(j == 1)+power_series(h, -q, j)[j])/(1+q))
        f = power_series(u, q-1, n)
        g = power_series(h, q-1, n)
        signed.append(g)
        for j in range(1, n+1):
            a = (q-1)*falling(q-2-q*j, j-1)/factorial(j)
            b = ((q-1)*(-1)**(j-1)*falling((j-2*q)/(1+q), j-1)
                 /((1+q)*factorial(j)))
            verify(bool(a) and f[j] == a, "escape Lagrange coefficient")
            verify(bool(b) and g[j] == b, "signed Lagrange coefficient")
    verify(signed[0] == [x*(-1)**j for j, x in enumerate(signed[1])],
           "negative sign branch after signed substitution")
    rows = {(1+q)*(1-j)-2 for j in range(n+1) for q in (q1, q2)}
    verify(len(rows) == 2*n+1, "one repeated power")
    print(f"Both Lagrange formulas and signed relation through order {n}: Q(sqrt(2)).")
    print(f"Escape moment rows of both signs: {len(rows)} exponents, one repetition.")


def beta_half(a):
    """B(a,1/2), divided by pi when a is a strict half-integer."""
    start = Q(1, 2) if a.denominator == 2 else Q(1)
    n = a-start
    verify(n >= 0 and n.denominator == 1, "beta recurrence")
    return (2 if start == 1 else 1) * prod(
        (start+i)/(start+Q(1, 2)+i) for i in range(int(n)))


def seed(m=9):
    # Differentiate the two factors before dividing by the Jacobi weight.
    coeff = add(*(scale([0]*(m-i)+mult(*([[1, -1]]*i)),
                        (-1)**i*comb(m, i)*falling(m+Q(3, 2), i)
                        * falling(m-Q(1, 2), m-i)) for i in range(m+1)))
    verify(len(coeff) == m+1 and coeff[-1] and eval_at(coeff, Q(1)),
           "seed degree and endpoint")

    def moment(j):
        return -sum(a*beta_half(m+Q(3, 2)+i-j) for i, a in enumerate(coeff))

    verify(all(moment(i) == 0 for i in range(m)), "vanishing moments")
    verify(moment(m) > 0 and moment(Q(1, 2)) > 0, "two endpoint signs")
    first, second = moment(-Q(1, 2)), moment(-Q(3, 2))
    verify(first < 0 and second/first == Q(418, 41), "ratio of beta values")
    verify(2*first-second/5 > 0, "variation on negative branch")
    print("Rodrigues polynomial: 2^m times coefficients in ascending order")
    print(*(a*2**m for a in coeff))
    print(f"L(1)..L(x^{m-1}) vanish, L(x^{m}) / pi = {moment(m)}")
    print("L(x^(-3/2))/L(x^(-1/2)) =", second/first, "> 10")


def ordered_integrals(rates, largest):
    """Compare races to direct integration by independent spacings.

    The state lists the indices of the active clocks in target finish order.
    A variable advancing beyond the last index must be the first on the list.
    """
    m = len(rates)

    @cache
    def race(state):
        if not state:
            return Q(1)
        result = Q(0)
        total = sum(rates[i] for i in state)
        for index, i in enumerate(state):
            if i+1 < m:
                after = state[:index]+(i+1,)+state[index+1:]
            elif index == 0:
                after = state[1:]
            else:
                continue
            result += rates[i]*race(after)/total
        return result

    density = [[(r, r*prod(s/(s-r) for s in rates[i:] if s != r))
                for r in rates[i:]] for i in range(m)]

    def spacings(word):
        value = Q(0)
        for terms in product(*(density[i] for i in word)):
            rate_sum = 0
            weight = Q(1)
            for r, a in reversed(terms):
                rate_sum += r
                weight *= a/rate_sum
            value += weight
        return value

    count = 0
    for k in range(1, largest+1):
        for word in product(range(m), repeat=k):
            verify(0 < race(word) <= 1 and race(word) == spacings(word),
                   "race and spacing integral")
            if len(set(word)) == 1:
                verify(race(word) == Q(1, factorial(k)), "exchangeable clocks")
            count += 1
    print("Exact word integrals by two methods:", count, "on rates", *rates)
    return race, density


def path_coefficients(n):
    # Compare the ordered operator formula against a direct expansion
    # of the integral equation on the original time half-line.
    rates = tuple(map(Q, (2, 3, 7)))
    race, density = ordered_integrals(rates, n-1)
    a = tuple(map(Q, (1, -3, 2)))
    b = tuple(map(Q, (2, 1, -1)))
    result = [Q(0)]*(n+1)
    for k in range(1, n):
        for word in product(range(len(rates)), repeat=k):
            # Raise each degree by 1 or 2, starting from the final operator.
            col = [Q(0), Q(1)]+[Q(0)]*(n-1)
            for i in reversed(word):
                col = [Q(0), Q(0)]+[
                    (j-1)*b[i]*col[j-1]+(j-2)*a[i]*col[j-2]
                    for j in range(2, n+1)]
            value = race(word)
            result = add(result, scale(col, value))

    # Use polynomials in t=exp(-u), incl. the Jacobian -1/t.
    def in_time(data):
        coeff = [Q(0)]*int(max(rates))
        for weight, pieces in zip(data, density):
            for rate, c in pieces:
                coeff[int(rate)-1] -= weight*c
        return coeff

    cubic, quadratic = in_time(a), in_time(b)
    state = [[], [Q(1)]]
    square = [[], []]
    for j in range(2, n+1):
        square.append(add(*(mult(state[l], state[j-l]) for l in range(1, j))))
        rhs = mult(quadratic, square[j])
        if j > 2:
            cube = add(*(mult(square[l], state[j-l]) for l in range(2, j)))
            rhs = add(rhs, mult(cubic, cube))
        row = [Q(0)] + [c/(i+1) for i, c in enumerate(rhs)]
        row[0] = -sum(row)
        state.append(row)
        verify(row[0] == result[j], "ordered differential operators")
    print(f"Return coefficients c_2..c_{n} (race = direct ODE)", *result[2:])


if __name__ == "__main__":
    escape_series(18)
    seed()
    ordered_integrals(tuple(map(Q, (11, 2, 5, 3))), 4)
    path_coefficients(7)

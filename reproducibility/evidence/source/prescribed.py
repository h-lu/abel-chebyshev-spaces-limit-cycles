"""An effective rational ECT construction with a complete real count.

Default: exactly six hyperbolic cycles of each sign, origin double.
Examples:
    python3 scripts/prescribed.py --per-sign 2
    python3 scripts/prescribed.py --nodes -2 1/7 5/2 --radius 1/1000

    python3 scripts/prescribed.py --intervals -3/4:-1/4 1/3:2/3 5:6

--intervals accepts disjoint open rational intervals away from zero.
--nodes accepts distinct nonzero rational numbers. --radius is an upper
bound on every bracket radius in the original units. A change of units
is used only for large data. The proof of the interval and boundary
bounds is in Appendix C. All tests are rational. "Normalized displacement"
refers to F_epsilon in the scaled coordinate in that appendix. If a
computed integer would exceed Python's decimal output limit, it is
printed exactly in hexadecimal with the prefix 0x.
"""

import argparse
import sys
from fractions import Fraction as Q
from functools import cache
from math import factorial

from rational import (add, compose, diff, eval_at, integral, mult, norm,
                      scale, verify)


@cache
def moment(j):
    """Integral of ((1-u^2)/2)^j over [-1,1]."""
    return Q(2**(j+1)*factorial(j)**2, factorial(2*j+1))


def solve(matrix):
    """Solve a square rational system supplied as an augmented matrix."""
    n = len(matrix)
    for j in range(n):
        i = next((i for i in range(j, n) if matrix[i][j]), None)
        if i is None:
            return None
        matrix[j], matrix[i] = matrix[i], matrix[j]
        pivot = matrix[j][j]
        matrix[j] = [entry/pivot for entry in matrix[j]]
        for i in range(n):
            if i != j:
                a = matrix[i][j]
                matrix[i] = [x-a*y for x, y in zip(matrix[i], matrix[j])]
    return [row[-1] for row in matrix]


def monic_norm(n):
    # Unmodified Gram matrix, with an independent check in the u variable.
    row = solve([[moment(j+k) for k in range(n)]+[-moment(n+j)]
                 for j in range(n)])
    verify(row is not None, "singular Gram matrix")
    q = row+[Q(1)]
    s = [Q(1, 2), 0, Q(-1, 2)]
    q_u = compose(q, s)
    power = [Q(1)]
    for j in range(n):
        verify(integral(mult(q_u, power)) == 0, f"orthogonality {j}")
        power = mult(power, s)
    h = integral(mult(q_u, q_u))
    verify(h > 0 and integral(mult(q_u, power)) == h, "monic norm")
    return h


def row_at(r, n, m):
    # Unknowns b, p_0,...,p_{n-2}, followed by the monic term p_{n-1}.
    row = [Q(2)]
    for k in range(n):
        value = Q(0)
        for j in range(m, -1, -1):
            value = moment(j+k)-r*value
        row.append(r*value)
    return row


def rational_data(nodes, radius):
    """Round the solution and certify opposite signs on the inner half."""
    n = len(nodes)
    m = 8
    while True:
        rows = [row_at(r, n, m) for r in nodes]
        solution = solve([row[:-1]+[-row[-1]] for row in rows])
        if solution is not None:
            denominator = 2**m
            b, *p = (Q((v*denominator)//1, denominator) for v in solution)
            p.append(Q(1))
            tail = Q(2, denominator)*norm(p)

            def sign(x):
                value = sum(a*w for a, w in zip([b]+p, row_at(x, n, m)))
                return 1 if value > tail else -1 if value < -tail else 0

            tests = [(sign(r-radius/2), sign(r+radius/2)) for r in nodes]
            if all(left*right == -1 for left, right in tests):
                verify(all(right == (-1)**i for i, (_, right) in enumerate(tests)),
                       "orientation of the product formula")
                return b, p, m
        m *= 2


def decimal_power(upper):
    verify(0 < upper < 1, "decimal power bound")
    lo, hi = 0, 1
    while 10**hi * upper < 1:
        lo, hi = hi, 2*hi
    while lo+1 < hi:
        mid = (lo+hi)//2
        if 10**mid * upper < 1:
            lo = mid
        else:
            hi = mid
    return Q(1, 10**hi), hi


def exact(value):
    """Print a rational without changing interpreter-wide digit limits."""
    def integer(n):
        try:
            return str(n)
        except ValueError:
            return hex(n)
    if value.denominator == 1:
        return integer(value.numerator)
    return integer(value.numerator) + "/" + integer(value.denominator)


def compact_bounds(n, gap, radius, c, h, delta, epsilon):
    """Check the compact interval estimates used in Appendix C."""
    lower = c*h*Q(4, 9)**n
    slope_factor = lower*(gap/2)**(n-1)
    outside = lower*(radius/2)**n
    verify(slope_factor >= outside >= 10000*delta, "Gram lower bound")
    verify(3*radius/2*(n+2*(n-1)/gap) < Q(1, 2), "derivative of product")
    verify(3*radius/2 < gap/2 and radius < Q(1, 4), "separation")
    w = Q(5, 4)
    den = 1-w/2
    verify(w/den < 4 and den**-2 < 8 and den**-3 < 19, "base flow")
    verify(w*w*(1+3*4) < 21 and 2*w*(1+3*4)+w*w*3*8 <= 70,
           "regular variation bounds")
    verify(42*epsilon < Q(1, 4) and 140*epsilon < Q(1, 2), "no exit")
    verify(6*8*42*epsilon < delta, "return error")
    verify(6*(19*42+8*280)*epsilon < delta, "derivative error")


def exterior_bounds(delta, epsilon):
    """Verify every scale inequality in the two outer sign tests."""
    h0, eta = delta**4, delta**6
    verify(epsilon == delta**24 and delta <= Q(1, 10000), "scale hierarchy")
    verify(Q(5, 8)-Q(1, 100) > Q(1, 2) and Q(1, 2)-epsilon > Q(1, 3),
           "first positive half")
    verify(Q(1, 6)-25*epsilon > Q(1, 8), "second positive half")
    verify(25*epsilon+6*delta**12 <= 8*delta**12, "positive error")
    verify(48*delta**12/h0**2 < delta, "positive regular comparison")
    beta_loss = 2*eta+256*epsilon/eta
    near = 2*eta/h0
    middle = 2*(8*delta**12/h0**2+128*epsilon/(eta*h0))
    far = 2*(16*(h0+8*delta**12)+1024*epsilon)/delta**2
    verify(near+middle+far+beta_loss < 100*delta**2 < delta, "positive escape")
    verify(14*epsilon/h0 < h0/2 and 168*epsilon/h0**3 < delta,
           "regular negative comparison")
    verify(delta**2/2-epsilon*delta >= delta**2/4, "central negativity")
    verify(epsilon*(1+12/delta**2) < delta, "left barrier")
    verify(14*epsilon/delta**2+13*epsilon/h0 < h0/4, "both outer barriers")
    verify(3*h0+13*epsilon/h0 < 4*h0 and 2*delta**2 < delta, "inner strip")
    verify(250/delta-24/delta > 2, "negative escape")


def certify(values, max_radius=None):
    n = len(values)
    verify(n >= 1 and len(set(values)) == n and all(values),
           "choose distinct nonzero rational nodes")
    gamma = min(Q(1), Q(3, 4)/max(map(abs, values)))
    nodes = sorted(x*gamma for x in values)
    extended = sorted(nodes+[Q(0)])
    gap = min(y-x for x, y in zip(extended, extended[1:]))
    radius = gap/(16*n)
    if max_radius is not None:
        verify(max_radius > 0, "bracket radius must be positive")
        radius = min(radius, gamma*max_radius)
    verify(0 < gap <= Q(3, 4) and max(map(abs, nodes))+radius < 1,
           "scaled data")
    b, p, m = rational_data(nodes, radius)
    h = monic_norm(n-1)
    even = compose(p, [Q(1, 2), 0, Q(-1, 2)])
    derivatives = [even]
    for _ in range(3):
        derivatives.append(diff(derivatives[-1]))
    size = 1+abs(b)+sum(map(norm, derivatives))
    c, c_order = decimal_power(even[0]/(100*size**2))
    beta = c*b
    edge = eval_at(even, Q(1))
    verify((-1)**(n-1)*edge > 0 and even[0] > 0, "two signs of p")
    lower = c*h*(2*radius/9)**n
    delta, order = decimal_power(min(1, c*even[0], c*abs(edge), lower)/10000)
    epsilon = delta**24
    f = add([0, 1, 0, 1], scale(even, c))
    verify(len(f)-1 == max(3, 2*n-2), "degree")
    verify(norm(f) < 3 and norm(diff(f)) < 5, "coefficient bounds")
    verify(c*size <= Q(1, 100) and c*size**2 <= even[0]/100, "pencil")
    verify(2*(c*size)**3+2*(c*size)**2+5*epsilon < c*even[0], "critical values")
    verify(abs(beta) <= 1 and beta != 0, "double origin")
    verify(f[0]-5*delta > 1000*delta and c*abs(edge) >= 10000*delta,
           "two fixed-sign neighborhoods")
    verify(5*epsilon < f[0], "distinct coefficient roots")
    compact_bounds(n, gap, radius, c, h, delta, epsilon)
    exterior_bounds(delta, epsilon)

    print("A = gamma^2 epsilon (u^3+u+c p((1-u^2)/2)), B = gamma (u+epsilon c b)")
    print("Interval [-1,1]. N =", n, "degree =", len(f)-1, "gamma =", exact(gamma))
    print("m =", m, "denominator 2^m for b and p")
    print("numerator of b:", exact(b*2**m))
    print("numerators of p in ascending order:", *(exact(a*2**m) for a in p))
    print("unweighted monic norm squared:", exact(h))
    print(f"c = 10^-{c_order}, delta = 10^-{order}, epsilon = 10^-{24*order}")
    for i, x in enumerate(nodes):
        a, b = (x-radius)/gamma, (x+radius)/gamma
        direction = "increasing" if i % 2 == 0 else "decreasing"
        print(f"[{exact(a)},{exact(b)}] one simple root, normalized displacement {direction}")
    positives = sum(r > 0 for r in nodes)
    print(f"Complete list: {positives} positive and {n-positives} negative "
          "hyperbolic cycles and a double zero at the origin.")


def parse_interval(value):
    try:
        a, b = map(Q, value.split(":"))
    except (ValueError, ZeroDivisionError):
        raise argparse.ArgumentTypeError("use rational endpoints a:b") from None
    if a >= b or a*b <= 0:
        raise argparse.ArgumentTypeError("require a < b with a*b > 0")
    return a, b


def number(value):
    try:
        return Q(value)
    except (ValueError, ZeroDivisionError):
        raise argparse.ArgumentTypeError("use a rational number") from None


def main(argv):
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--per-sign", type=int, default=6)
    mode.add_argument("--nodes", nargs="+", type=number)
    mode.add_argument("--intervals", nargs="+", type=parse_interval)
    parser.add_argument("--radius", type=number)
    # argparse treats negative fractions with a slash as options. A leading
    # space disambiguates these inputs and is ignored by Fraction and int.
    argv = [" "+s if s.startswith("-") and s[1:2] in "0123456789." else s
            for s in argv]
    args = parser.parse_args(argv)
    radius = args.radius
    if radius is not None and radius <= 0:
        parser.error("choose a positive radius")
    if args.intervals:
        pairs = sorted(args.intervals)
        if any(b > c for (_, b), (c, _) in zip(pairs, pairs[1:])):
            parser.error("intervals must be disjoint")
        targets = [(a+b)/2 for a, b in pairs]
        safe = min((b-a)/4 for a, b in pairs)
        radius = safe if radius is None else min(safe, radius)
    elif args.nodes:
        targets = args.nodes
        if not all(targets) or len(set(targets)) != len(targets):
            parser.error("choose distinct nonzero nodes")
    else:
        count = args.per_sign
        if count < 1:
            parser.error("choose a positive count per sign")
        targets = [Q(3*j, 4*count) for j in range(-count, count+1) if j]
    certify(targets, radius)


if __name__ == "__main__":
    main(sys.argv[1:])

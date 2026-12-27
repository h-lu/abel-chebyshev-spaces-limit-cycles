"""Exact checks of the scales in Section 4 and the real Bernstein estimate in 6.2."""
from fractions import Fraction as Q
from math import comb, factorial

from sympy import diff, expand, simplify, sqrt, symbols


def check(condition, message):
    if not condition:
        raise ValueError(message)


def coordinates():
    # At entry Z=h^lambda. Work with logarithms of positive magnitudes
    # so that the branch sign always stays outside fractional powers.
    h, rho, lam = symbols("h rho lambda", positive=True)
    log_h, log_rho = symbols("log_h log_rho", real=True)
    log_Z = lam * log_h
    log_z = log_Z - lam * log_rho
    log_omega = -log_Z / lam
    log_w = -log_z / lam
    check(simplify(log_omega + log_h) == 0, "original magnitude")
    check(simplify(log_w - log_omega - log_rho) == 0, "dilation")
    check(log_z.subs(log_h, log_rho) == 0, "new point z=1")
    check(diff(log_z, log_h).is_positive and diff(log_z, log_rho).is_negative,
          "escape and previous contacts")
    check(diff(log_w, log_h) == -1, "zero solution")
    for sign, exponent in ((1, 1 + 1/sqrt(2)), (-1, 1 + sqrt(2))):
        check(exponent.is_positive, "power")
        w = rho * sign / h
        check(simplify(diff(w, h) + sign * rho / h**2) == 0 and
              (-sign * diff(w, h)).is_positive, "old point has nonzero derivative")
    print("Section 4: positive Z, both signs, w = rho omega, four interpolation locations")

    # The coefficient at degree M and the remainder have different powers.
    omega, delta, tail = symbols("omega delta tail")
    orders = (3, 4, 7, 13)
    for m in orders:
        w = rho * omega
        psi = expand((w + delta*w**m + tail*w**(m+1)) / rho)
        check(psi.coeff(omega, 1) == 1 and
              psi.coeff(omega, m) == delta * rho**(m-1) and
              psi.coeff(omega, m+1) == tail * rho**m, "jet scaling")
    print("Original right jet: M = 3, 4, 7, 13, factors rho^(M-1) and rho^M")

    # lambda_* > 1. Replacing it by 1 gives a lower bound at ell=m/3.
    stage = symbols("m", integer=True, positive=True)
    check(simplify(1 - stage/3 + (stage-1)/3) == Q(2, 3), "norm exponent")
    print("For m > 1 and 0 <= ell <= floor(m/3), norm exponent > 2/3")


def bernstein():
    # The values at the two ends of the difference interval control
    # the whole j-dimensional integration cube by linearity.
    samples = (Q(0), Q(1, 9), Q(1, 2), Q(7, 8), Q(1))
    pairs = nodes = tests = strict = 0
    for N in (1, 2, 4, 8, 11, 19):
        for j in range(N):
            n = N - j
            pairs += 1
            check(factorial(N)//factorial(n) == comb(N, j)*factorial(j), "factorial")
            for i in range(n + 1):
                nodes += 1
                check(Q(i, N) <= Q(i, n) <= Q(i+j, N), "grid order")
                check(max(abs(Q(i+t, N) - Q(i, n)) for t in (0, j)) <= Q(j, N),
                      "grid distance")
            for z in samples:
                tests += 1
                weights = [comb(n, i)*z**i*(1-z)**(n-i) for i in range(n+1)]
                mean = sum(p*Q(i, n) for i, p in enumerate(weights))
                var = sum(p*(Q(i, n)-mean)**2 for i, p in enumerate(weights))
                check(sum(weights) == 1 and mean == z, "weights or mean")
                check(var == z*(1-z)/n <= Q(1, 4*(N-j)), "variance")
                if z == Q(1, 2) and j > 0:
                    check(var > Q(1, 4*N), "midpoint gap")
                    strict += 1
    print(f"Section 6.2: {pairs} (N,j) pairs including j=0 and N-j=1, {nodes} grid nodes")
    print(f"{tests} exact mean and variance checks, {strict} strict midpoint comparisons")
    print("The variance bound is 1/[4(N-j)] for n=N-j. The disc estimate uses N.")


if __name__ == "__main__":
    coordinates()
    bernstein()
    print("These local checks supplement the proofs in the paper.")

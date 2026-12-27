"""Exact local checks for R1. No ODE solver or historical certificate is run."""
from __future__ import annotations

from sympy import Function, Matrix, Poly, S, diff, eye, simplify, sqrt, symbols, zeros
from bundle import require


def zero(expr) -> None:
    require(simplify(expr) == 0, f"nonzero expression: {expr}")


def first_variation() -> None:
    u, r, c, a, b = symbols("u r c a b")
    p = Function("p")
    s = (1-u**2)/2
    x = r/(1+r*s)
    zero(diff(x, u) - u*x**2)
    zero(x.subs(u, -1) - r)
    zero(x.subs(u, 1) - r)
    zero(diff(s, u) + u)
    f = u**3 + u + c*p(s)
    for original, target in zip((S.One, u, u**2, f), (1, 0, u**2, c*p(s)), strict=True):
        zero((original + original.subs(u, -u))/2 - target)
    zero((f*x + (f*x).subs(u, -u))/2 - c*p(s)*x)
    change = Matrix([[1, 0, 0], [-a, 1, 0], [-b, 0, 1]])
    zero(change.det() - 1)
    eps = symbols("eps")
    pi, residual = Function("Pi"), Function("F")
    displacement = eps*r*pi(eps)*residual(eps)
    derivative = diff(displacement, eps).subs(eps, 0).subs(pi(0), r)
    zero(derivative - r**2*residual(0))
    print("Center ODE and endpoints, ordered even projection, centering and first variation verified")


def transitions() -> None:
    w, t, u = symbols("w t u")
    rho, delta, kappa = symbols("rho delta kappa", positive=True)
    a = sqrt(2)
    for alpha, beta in ((a, 1), (1, a)):
        q = beta/alpha
        v = alpha*(1+kappa)
        offset = (v-alpha)*(v+beta)**q
        zero(offset - alpha*kappa*(alpha*(1+kappa)+beta)**q)
        require(simplify(offset).is_positive is True, "empty-support offset sign")
    primitive = -(a-1)*u**2
    zero(diff(primitive, u) + 2*(a-1)*u)
    zero(primitive.subs(u, sqrt(1+kappa)) - primitive.subs(u, -1) + (a-1)*kappa)
    print("Both initial offsets are positive for kappa > 0, integral of B is -(sqrt(2)-1) kappa")

    q, C = 1/a, a+1
    y = symbols("y")
    implicit = (y-C*t)*y**q - 1
    h1 = -diff(implicit, t).subs({t: 0, y: 1})/diff(implicit, y).subs({t: 0, y: 1})
    zero(h1 - a)
    terminal = w/(1+h1*w-w)
    zero(diff(terminal, w).subs(w, 0) - 1)
    zero(diff(terminal, w, 2).subs(w, 0)/2 - (1-a))
    print("Implicit H'(0) = sqrt(2), J'(0) = 1, [w^2]J = 1-sqrt(2)")

    # Work modulo w^(M+1), so the left transition equals w. Check
    # Pi(J(w)) = J(Psi_R(w)) allowing arbitrary higher coefficients of J.
    for order in range(3, 10):
        right = ((rho*w + delta*(rho*w)**order)/rho).expand()
        lead = delta*rho**(order-1)
        zero(right - w - lead*w**order)
        coeffs = (0, 1, 1-a, *symbols(f"j3:{order+1}"))
        change = sum(coeffs[n]*w**n for n in range(1, order+1))
        # The leading power of J(w)^M is w^M. Only its linear term contributes.
        residual = Poly(change.subs(w, right) - change - lead*w**order, w)
        for n in range(order+1):
            zero(residual.nth(n))
    print("M = 3..9, scaled right jet and conjugated return agree through M for arbitrary higher J terms")


def scaled_rows() -> None:
    z, h, xi = symbols("z h xi")
    rho = symbols("rho", positive=True)
    # Columns are powers of (xi^2 - 1) at xi = 1+z. Rows are Taylor coefficients.
    terms = [Poly(((1+z)**2-1)**j, z) for j in range(10)]
    transform = Matrix(10, 10, lambda i, j: terms[j].nth(i))
    require(transform.is_lower and list(transform.diagonal()) == [2**i for i in range(10)],
            "coordinate change at the new point")
    m = 9
    for j in range(m+1):
        zero(((h**(2*j)).subs(h, rho*xi)/rho**(2*m)).coeff(xi, 2*j)
             - rho**(2*j-2*m))
    for j in range(10):
        scaled = (h-rho)**j/rho**(2*m)
        zero(Poly(scaled.subs(h, rho*(1+z)), z).nth(j) - rho**(j-2*m))
    print("m = 9, zero rows j = 0..9, new-point rows j = 0..9, triangular diagonal 2^j")

    # Scalar blocks illustrate the role of the full residual and the old rows.
    a, b, d = symbols("a b d", nonzero=True)
    eta = symbols("eta")
    for L in (Matrix([[a]]), Matrix([[a, 0], [b, d]])):
        n = L.rows
        error = Matrix(n, n, symbols(f"e0:{n*n}"))*eta
        full = eye(n)-L.inv()*(L+error)
        difference = eye(n)-L.inv()*error
        require(full.subs(eta, 0) == zeros(n) and difference.subs(eta, 0) == eye(n),
                "iteration derivative")
    print("One- and two-block scalar models, limiting derivatives 0 for full residual and I for difference")
    print("Finite algebra checks only. The general arguments and all limits are in the paper.")


if __name__ == "__main__":
    first_variation()
    transitions()
    scaled_rows()

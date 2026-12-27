"""Finite consistency checks specific to the revised formulas.

All calculations are algebraic. No ODE solver, numerical continuation,
historical certificate, independent audit or parameter search is used.
"""
from __future__ import annotations

from math import factorial, prod

from sympy import Function, Matrix, Poly, Rational, S, binomial, cancel, diff, exp, expand, symbols

from bundle import require


def zero(expr):
    require(cancel(expr) == 0, f"failed identity: {expr}")


def extension():
    t, T, h = symbols("t T h")
    u = 2*t/T - 1
    for cubic in (u**3, u**3 + u):
        zero(diff(cubic - (2/T)**3*t**3, t, 3))
        zero(t**3 + (T/2)**3*h - (T/2)**3*((cubic+h) - (cubic - (2/T)**3*t**3)))
    # For arbitrary jets the product rule is a lower triangular matrix.
    # Do not assume a constant g_0 in the successive reductions.
    for j in range(1, 8):
        jets = symbols(f"g0:{j+1}")
        product = Matrix(j+1, j+1, lambda a, b: binomial(a, b)*jets[a-b] if a >= b else 0)
        zero(product.det() - jets[0]**(j+1))
        monomials = Matrix(j+1, j+1, lambda a, b: diff(t**b, t, a))
        zero(monomials.det() - prod(factorial(i) for i in range(j+1)))
        # Multiply the entire monomial basis by a nonconstant first function.
        g = 1 + t**2
        values = {jets[i]: diff(g, t, i) for i in range(j+1)}
        W = Matrix(j+1, j+1, lambda a, b: diff(g*t**b, t, a))
        require((W-product.subs(values)*monomials).applyfunc(expand).is_zero_matrix,
                "Leibniz product matrix")
        reduced = Matrix(j, j, lambda a, b: diff(t**(b+1), t, a+1))
        zero(monomials.det() - reduced.det())
    print("A: both affine normalizations, monomial and product-rule determinants j=1..7")


def projections_and_signs():
    u, eps, beta, v = symbols("u eps beta v")
    # The signs are relative to the old u coordinate. For u=theta*U the
    # interval in the proof has f_eps=-theta*F, and |eps beta| <= U/2.
    U, F, h, w = symbols("U F h w", positive=True)
    for theta in (1, -1):
        derivative = u + eps*beta - eps*(-theta*F)/v
        actual = (u*derivative).subs(u, theta*U).subs(beta, theta*(h-U/2)/eps)
        zero(actual - U**2/2 - U*h - eps*U*F/v)
    # Check the standardized first column and the mean-zero triangular
    # change on an even polynomial with three distinct interior zeros.
    z = (1-u**2)/2
    P = (z-Rational(1, 8))*(z-Rational(1, 4))*(z-Rational(3, 8))
    f = u**3 + u + w*P
    triple = Matrix([1, u**2, w*P])
    def mean(f):
        return f.integrate((u, -1, 1))/2
    center = Matrix([[1, 0, 0], [-mean(u**2), 1, 0], [-mean(f), 0, 1]])
    adjusted = center * triple
    for length in (1, 2, 3):
        zero(center[:length, :length].det() - 1)
    zero(adjusted[2] - (f+f.subs(u, -u))/2 + mean(f))
    zero(mean(adjusted[1]))
    zero(mean(adjusted[2]))
    # Recover the sign factors at two distinct simple crossings.
    left, right, c = symbols("left right c")
    P = c*(u-left)*(u-right)
    zero(diff(P, u).subs(u, left) + diff(P, u).subs(u, right))
    a = symbols("a")
    g = Function("g")
    t = symbols("t")
    actual = diff(-2*u*(a*u**2+g(u**2)), u, 3)
    expected = -12*a-12*g(t).diff(t)-48*t*g(t).diff(t, 2)-16*t**2*g(t).diff(t, 3)
    zero(actual - expected.subs(t, u**2))
    print("A: centered even prefixes on a cubic in s, signed derivative for both signs of u")
    print("B: simple crossing signs and full third derivative of (4.1) on each half")


def even_equations():
    # After division by eps, a free row can vary at eps=0.
    # No computation of the Rodrigues seed or of its moments is needed.
    eps, h, q, d = symbols("eps h q d")
    analytic = eps*(q + eps*d + h**2)
    zero(diff(analytic, q).subs(eps, 0))
    zero(diff(cancel(analytic/eps), q).subs(eps, 0) - 1)
    for m in (1, 3, 9):
        for j in range(m):
            # s^m sqrt(s) s^{-j} = s^{3/2} s^{m-1-j}.
            require(m + S.Half - j == Rational(3, 2) + (m-1-j), "weight exponent")
        triangular = Matrix(m, m, lambda i, j: binomial(-S.Half, i-j)*binomial(S.Half, j)
                            if j <= i else 0)
        require(triangular.det() != 0, "singular change from moments to even coefficients")
    print("C: analytic division before differentiation, even-row weight and triangular")
    print("   change in (5.9) for m=1,3,9, without evaluating the moments")


def targets():
    # At the two interpolation points model only the stated Taylor data.
    # These local polynomials need not come from a common density.
    z, h, b, c, D, E, rho, a = symbols("z h b c D E rho a")
    for m, k in ((1, 1), (2, 5), (9, 1), (9, 4), (10, 7), (13, 17)):
        H0 = D*z**(m+1) + E*z**(m+2)
        H1 = D*z**k + E*z**(k+1)    # Here z is the increment from 1.
        I0 = Poly(cancel((H0-b*z**m)/c), z)
        I1 = Poly(cancel((H1-b*(1+z)**m)/c), z)
        zero(I1.nth(0) + b/c)
        zero(I0.nth(m) + b/c)
        require(all(I0.nth(j) == 0 for j in range(m)), "integral at zero")
        S0 = Poly(H0.subs(z, h**2), h)
        S1 = Poly(H1.subs(z, 2*h+h**2), h)
        require(all(S0.nth(j) == 0 for j in range(2*m+2)), "origin")
        zero(S0.nth(2*m+2)-D)
        require(all(S1.nth(j) == 0 for j in range(k)), "new contact")
        zero(S1.nth(k)-2**k*D)
        zero(rho**(2*m)*S1.nth(k)/rho**k - 2**k*rho**(2*m-k)*D)
        if m >= 9:
            require(4*m-6-(2*m+1) == 2*m-7 > 0, "old rows")
            require(2*m-3-2*(m//2) > 0, "real derivative budget")
            zero(rho**2 * rho**(2*m-2) / rho**(2*m) - 1)
            zero((rho**(2*m-1)*(a*rho+rho)+rho**(2*m+1))/(a*rho)**(2*m)
                 - (a**(1-2*m)+a**(-2*m)+rho*a**(-2*m)))
    print("C: jets of H and I, orders after squaring, target 2^k D, undoing the scale")
    print("   (m,k) = (1,1), (2,5), (9,1), (9,4), (10,7), (13,17)")
    print("   For m >= 9 in these cases, old-row remainder, real budget and (6.5) scaling")


def transformations():
    z, s, a, x, step = symbols("z s a x step")
    integrand = exp(a*z)*exp(-z*s)
    zero(diff(integrand, z) - (a-s)*integrand)
    # Compare direct forward differences with repeated integration, on a
    # monomial basis with symbolic starting point and step.
    for degree in range(9):
        f = x**degree
        for j in range(1, 5):
            integral = diff(f, x, j)
            for _ in range(j):
                primitive = Poly(integral, x).integrate().as_expr()
                integral = expand(primitive.subs(x, x+step) - primitive)
            direct = sum((-1)**(j-i)*binomial(j, i)*f.subs(x, x+i*step)
                         for i in range(j+1))
            zero(direct - integral)
    print("C: Laplace kernel derivative and 36 symbolic Bernstein difference integrals")
    print("Finite algebra checks only. All general results depend on the analytic proofs.")


if __name__ == "__main__":
    extension()
    projections_and_signs()
    even_equations()
    targets()
    transformations()

# One rational example with twelve simple nonzero returns

This is the default example of the original Appendix C.1, Proposition C.1. The proof below specializes its estimates to [the deposited rational data](data/prescribed.txt). The only manuscript result it needs beyond the return identity is Lemma 3.1. All finite arithmetic comparisons are those of [the recorded program](source/prescribed.py). The [evidence record](README.md) identifies the original run.

## Equation and claim

Use \(u\in[-1,1]\). Let \(s=(1-u^2)/2\) and \(P(u)=p(s)\). Read \(b\) and the twelve coefficients of \(p\) in increasing powers of \(s\) from lines 4–5 of the data file by dividing each integer by \(2^{128}\). In particular \(p\) is monic of degree 11. Set

\[
 c=10^{-16},\qquad \delta=10^{-86},\qquad
 \varepsilon=\delta^{24}=10^{-2064},\qquad \beta=cb,
\]
\[
 f=u^3+u+cP(u),\qquad
 A=\varepsilon f,\qquad B=u+\varepsilon\beta .
\]

The scale factor in the data is \(\gamma=1\). The centers \(r_i\), in increasing order, are \(\pm j/8\) for \(1\le j\le6\). Put \(N=12\), \(d=1/8\), \(\ell=d/(16N)=1/1536\). Each interval \((r_i-\ell,r_i+\ell)\) contains exactly one simple fixed point. The only other fixed point on the whole return domain is zero, of order two. The coefficient geometry in Theorem A holds with \((1,u,u^2,f)\) on the closed interval.

## From rounded parameters to signed margins

Let \(\mu\) be the image of Lebesgue measure under \(u\mapsto s\). The normalized displacement is
\[
 F_\varepsilon(r)=2\beta+\int_{-1}^1 f(u)x(u,r)\,du,\qquad
 \Pi_\varepsilon(r)-r=\varepsilon r\Pi_\varepsilon(r)F_\varepsilon(r).
\]
At zero perturbation, \(x=r/(1+rs)\), so \(F_0/c\) has truncation
\[
 T_m(r)=2b+\sum_{j=0}^m r(-r)^j\int p(s)s^j\,d\mu,\qquad
 \int s^j\,d\mu=\frac{2^{j+1}(j!)^2}{(2j+1)!}.
\]
Here \(\|\cdot\|_1\) denotes the sum of absolute coefficients in the indicated polynomial variable. Since \(0\le s\le1/2\), the geometric tail on \(|r|\le1\) is at most \(2^{1-m}\|p\|_1\). The routine `rational_data` solves for \(b\) and the lower coefficients at the centers and rounds them down to multiples of \(2^{-m}\). At \(m=128\) the exact values of \(T_m(r_i\pm\ell/2)\) have opposite signs and absolute values greater than this error. Hence \(F_0\) has twelve distinct zeros \(\xi_i\) with \(|\xi_i-r_i|<\ell/2\). Applying Lemma 3.1 at these actual zeros gives
\[
 F_0(r)=c(-1)^{N-1}\prod_i(r-\xi_i) I(r),\qquad
 I(r)=\frac{\displaystyle\int\frac{p(s)^2}{(1+rs)\prod_i(1+\xi_i s)}\,d\mu}
                 {\displaystyle\prod_{p(v)=0}(1+rv)} .
\]
They are all its zeros on \(r>-2\), all simple. In particular \(b\ne0\). The \(N-1\) simple roots of \(p\) are in \((0,1/2)\), so \(P(0)>0\) and \(\operatorname{sgn}P(1)=(-1)^{N-1}\).

The least squared norm of a monic polynomial of degree 11 for \(d\mu\) is
\[
 H_q=\frac{131072}{3112897815792828194230125}.
\]
The routine `monic_norm` solves the Gram equations and checks them by integration in \(u\). Orthogonality gives \(\int p^2\,d\mu\ge H_q\). With \(M=1+|b|+\sum_{j=0}^3\|P^{(j)}\|_1\), the exact size comparisons in `certify` are
\[
 100c M^2\le P(0),\qquad
 10^4\delta\le\min\{1,cP(0),c|P(1)|,cH_q(2\ell/9)^N\}.
\]
In particular \(cM\le1/100\), \(|f|<3\), \(|f'|<5\), \(0<|\beta|<1\).

For \(R=\max(1,|r|)\) and \(r>-2\) we have \(I(r)\ge H_q(4/9)^N R^{-N}\). Indeed each \(1+\xi_i s\le3/2\), and \(1+rs\) and all \(1+rv\) in the formula are at most \(3R/2\). Outside the brackets every \(|r-\xi_i|\ge\ell R/2\), using \(|r_i|\le3/4\). Hence \(|F_0|\ge10^4\delta\) there. On \([-1,1]\) logarithmic differentiation gives \(|I'/I|\le N\), since \(s/(1+rs)\) and \(v/(1+rv)\) are at most one. In the \(i\)th bracket let \(S_i=F_0/(r-\xi_i)\). Separation of the centers gives
\[
 |S_i|\ge cH_q(4/9)^N(d/2)^{N-1}\ge10^4\delta,\qquad
 |(r-\xi_i)S_i'/S_i|\le\tfrac32\ell\big(N+2(N-1)/d\big)<1/2 .
\]
Thus \(|F_0'|\ge5000\delta\) there. Its sign is \((-1)^{i-1}\) for \(i=1,\ldots,N\).

## The actual return on the compact range

For \(|r|\le1\) write \(x=g(u,w)=w/(1+sw)\), so \(w(-1)=r\) and \(w'=\varepsilon w^2(\beta+fg)\). While \(|w|\le5/4\), the bounds on \(|g|,|g_w|,|g_{ww}|\) are \(4,8,19\). The right side for \(w\) and its derivative in \(w\) are bounded by \(21\varepsilon,70\varepsilon\). Hence \(|w-r|\le42\varepsilon<1/4\) excludes exit, and \(|w_r-1|\le e^{140\varepsilon}-1\le280\varepsilon\). Integration gives
\[
 |F_\varepsilon-F_0|\le2016\varepsilon<\delta,\qquad
 |F_\varepsilon'-F_0'|\le6(19\cdot42+8\cdot280)\varepsilon<\delta .
\]
These are the comparisons in `compact_bounds`. They give the twelve simple roots, no others on \([-1,1]\) for the normalized function, and a double origin for the displacement.

## Positive escape

The following two exterior arguments use the scale inequalities of `exterior_bounds`. Suppose a solution closes at \(r\ge1\) and let \(h=1/r\), \(H=\delta^4\), \(\eta=\delta^6\). Measure \(t=1-|u|\) inwards and write \(U=1-t\), \(s=t-t^2/2\), \(g_0=U+U^3\), \(a=cP(U)\). The two reciprocals \(y_j=1/x\) satisfy
\[
 y_j'=U\pm\varepsilon\beta+\varepsilon(g_0\pm a)/y_j,\qquad y_j(0)=h,
\]
with upper signs on the right. Up to \(t=1/2\), \(g_0\ge5/8\) gives \(y_j\ge h+t/3\) and \(y_j^2\ge\varepsilon t\). On the rest, \(y_j'\ge-25\varepsilon\) until a first possible equality \(y_j=h+1/8\). This excludes equality since \(1/6-25\varepsilon>1/8\). Consequently
\[
 y_j\ge h+t/8,\qquad |y_j-h-s|\le25\varepsilon+6\sqrt\varepsilon\le8\sqrt\varepsilon .
\]
When \(h\ge H\), we obtain \(|F_\varepsilon-F_0|\le48\sqrt\varepsilon/H^2<\delta\), which excludes closure.

If \(h<H\), use \(y_R(1)=y_L(1)\). Solving the linear equation for \(y_R-y_L\) gives
\[
 \int_0^1 W\big(2\beta+a(1/y_R+1/y_L)\big)\,dt=0,\qquad
 W(t)=\exp\left(-\varepsilon\int_t^1\frac{g_0}{y_Ry_L}\,dw\right).
\]
Here \(W\) is an integrating factor. We have \(0\le1-W\le128\varepsilon/t\). Compare with \(F_0(1/H)=\int_0^1(2\beta+2a/(H+s))\,dt\), of sign \(\sigma=(-1)^{N-1}\). Since \(c|P(1)|\ge10^4\delta\) and \(|a'|\le1/100\), \(\sigma a>0\) up to \(t=\delta\).

Multiply both integrals by \(\sigma\). The possible loss in the constant term is at most \(2\eta+256\varepsilon/\eta\). Up to \(t=\eta\) discard the nonnegative terms with \(a\) in the first integral at loss at most \(2\eta/H\). On \([\eta,\delta]\), \(y_j\le H+s+8\sqrt\varepsilon\) gives
\[
 \frac W{y_j}\ge\frac1{H+s}-\frac{8\sqrt\varepsilon}{H^2}
                    -\frac{128\varepsilon}{\eta H}.
\]
On \([\delta,1]\), \(y_j\ge t/8\) and \(H+s\ge t/2\) give
\[
 \left|\frac W{y_j}-\frac1{H+s}\right|
 \le\frac{16(H+8\sqrt\varepsilon)+1024\varepsilon}{\delta^2}.
\]
The sum of these losses, counting both halves with \(|a|\le1\), is less than \(100\delta^2<\delta\). This contradicts \(|F_0(1/H)|\ge10^4\delta\).

## Negative escape

For a closed solution at \(r\le-1\) put \(v=-1/x>0\), \(h=-1/r\). Then
\[
 v'=u+\varepsilon\beta-\varepsilon f/v,\qquad
 \int_{-1}^1f/v\,du=2\beta .
\]
If \(h\ge1/2+H\), up to first contact with \(v=H/2\) we have \(|v-(h-s)|\le14\varepsilon/H<H/2\). This excludes contact, and \(|F_\varepsilon-F_0|\le168\varepsilon/H^3<\delta\) precludes closure.

If \(h<1/2+H\), then \(f>1000\delta\) on \(|u|\le\delta\) by the bounds on \(cP(0)\) and \(|f'|\). There \(v'\le u+\varepsilon\), so \(v(-\delta)>\delta^2/2-\varepsilon\delta\). Going backwards to \(-1\), \(v\ge\delta^2/4\) since on that barrier \(v'\le-\delta+\varepsilon(1+12/\delta^2)<0\). Integration gives \(h\ge1/2-14\varepsilon/\delta^2\).

From either endpoint on \(\delta^2\le |u|\le1\) we obtain
\[
 v\ge u^2/4,\qquad |v-(h-s)|\le13\varepsilon/H.
\]
The latter estimate holds up to any first equality in the former since \(u^2\ge H\). Equality is excluded by \(14\varepsilon/\delta^2+13\varepsilon/H<H/4\). On \([\delta^2,2\delta^2]\) we have \(v\le4H\). Hence
\[
 \int_{|u|\le\delta}f/v\,du\ge250/\delta,\qquad
 \int_{|u|\ge\delta}|f/v|\,du\le24/\delta .
\]
This contradicts \(|2\beta|\le2\), including for data outside the original unperturbed domain.

## Geometry

The estimates \(cM\le1/100\), \(5\varepsilon<cP(0)\) give \(f',f'''>0\) and \(f(-\varepsilon\beta)>0\). Thus we have an ECT system and distinct simple interior zeros of the two increasing coefficients. The ratio \(f/B\) is above \(3/2\) at both \(\pm1\) and below \(3/2\) at both \(\pm1/2\). Since \(B\) has the sign of \(u\) there, any \(f-\alpha B\) takes both signs by testing the first pair for \(\alpha\le3/2\) and the second pair otherwise. For \(\alpha=3/2\) there are three sign changes, hence exactly three simple zeros.

Finally \((Bf'-f)'=Bf''\). At \(-\varepsilon\beta\), \(Bf'-f<0\). At the unique zero \(u_0\) of \(f''\) we have \(|u_0|\le cM\), and
\[
 Bf'-f\le2(cM)^3+2(cM)^2+5\varepsilon-cP(0)<0 .
\]
The endpoint values of \(Bf'-f\) have opposite signs by comparison with \(2u^3\). Thus there is one simple interior zero. The Wronskian of \(A,B\) is \(-\varepsilon(Bf'-f)\).

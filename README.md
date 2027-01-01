# Limit cycles of Abel equations in Chebyshev spaces of dimension four and higher

[![Lean formal verification](https://github.com/h-lu/abel-chebyshev-spaces-limit-cycles/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/abel-chebyshev-spaces-limit-cycles/actions/runs/52093997377)

**Formalization scope:** Theorems A, B, C and Corollary 3.3: all four principal targets passed official verification. [official run](https://github.com/h-lu/abel-chebyshev-spaces-limit-cycles/actions/runs/52093997377).

**Haibo Lu** · Shanghai Institute of Technology, Shanghai, China

[Paper (PDF, 20 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Reproducibility archive](reproducibility.tar.gz) · [Checksums](SHA256SUMS) · [Zenodo (DOI)](https://doi.org/10.5281/zenodo.25674177) · [Hexagon (2612.08974v1)](https://hexagonmath.org/2612.08974v1)

**Main result.** A common extended Chebyshev coefficient space of dimension three gives a sharp bound of two nonzero limit cycles. Starting at dimension four, there is **no bound depending only on the dimension**. In dimension four, one can prescribe every finite cycle configuration by choosing a suitable polynomial space, and construct individual smooth equations with infinitely many isolated cycles.

## The equation and the original question

Consider the reduced Abel equation

$$
\frac{dx}{dt}=A(t)x^3+B(t)x^2,\qquad 0\le t\le T,\quad T>0.
$$

For the solution with initial value $x(0;r)=r$, define its real return domain, return map and displacement by

$$
\begin{aligned}
\mathcal D&=\lbrace r\in\mathbb R:x(t;r)\text{ exists for every }t\in[0,T]\rbrace,\\
\Pi(r)&=x(T;r),\qquad \Delta(r)=\Pi(r)-r .
\end{aligned}
$$

A **limit cycle** is an isolated fixed point of the return map. Its multiplicity $m(r)$ is the order of the zero of $\Delta$; its leading sign $\sigma(r)$ is the sign of the first nonzero Taylor coefficient. The coefficients need not be equal at the two time endpoints. Since $\Pi(0)=0$ and $\Pi'(0)=1$, the zero solution is counted separately.

Suppose $A,B$ belong to a common $d$-dimensional extended Chebyshev (ET) space with a positive first generator. Every nonzero function in the space has at most $d-1$ zeros on $[0,T)$, counted with multiplicity. An extended **complete** Chebyshev (ECT) basis satisfies the corresponding zero bound for every initial segment. Our constructions have the stronger ECT property on the closed interval.

Huang, Tian and Zhao proved the sharp bound of two nonzero limit cycles, counted with multiplicity, in dimension three. They asked: **does a bound depending only on $d$ exist when $d\ge 4$?**

## Theorem A and Corollary 3.3 — Exact finite prescription and unboundedness

Fix $T>0$. Theorem A allows an arbitrary finite list of distinct nonzero real numbers $r_1,\ldots,r_k$ and integers $m_0\ge2$, $m_i\ge1$. Put

$$
N=m_0-2+\sum_{i=1}^{k}m_i.
$$

There is a polynomial $f$ of degree at most $\max(3,2N-2)$ such that

$$
\begin{gathered}
V=\mathrm{span}(1,t,t^2,f(t)),\qquad (1,t,t^2,f(t))\ \text{is ECT on }[0,T],\\
A,B\in V,\qquad
\mathrm{Fix}(\Pi)=\lbrace 0,r_1,\ldots,r_k\rbrace,\\
m(0)=m_0,\qquad m(r_i)=m_i\quad(1\le i\le k).
\end{gathered}
$$

Thus the prescribed list is **complete**: no other nonzero closed initial values occur anywhere in the real return domain. For example, one may prescribe exactly the three nonzero initial values $-2,1,3$ with orders $1,2,3$, respectively, and a double origin. The same theorem works for arbitrarily long lists.

**Corollary 3.3** extends this finite prescription to a polynomial space of every fixed dimension $d\ge4$ (with ECT basis starting at 1). In particular,

$$
\forall d\ge4,\ \forall K\ge1,\quad
\exists V_d\subset\mathbb R[t],\ \dim V_d=d,\quad
A,B\in V_d:\quad
\mathrm{card}\lbrace\text{simple nonzero limit cycles}\rbrace\ge K.
$$

The dimension remains fixed, but the coefficient space can depend on the list.

## Theorem B — Infinite sequences at finite boundaries

For arbitrary $T>0$, $M\ge2$, prescribed positive orders $k_{\theta,n}$ and signs $s_{\theta,n}\in\lbrace-1,1\rbrace$, where $\theta=\pm1$, there are **smooth** functions $f,A,B$ on the closed time interval, with $(1,t,t^2,f)$ ECT and both coefficients in its span. Their equation has a bounded return domain $\mathcal D=(\alpha,\beta)$ and realizes two infinite sequences:

$$
\alpha \lt \cdots \lt r_{-,2} \lt r_{-,1} \lt 0 \lt r_{+,1} \lt r_{+,2} \lt \cdots \lt \beta.
$$

$$
r_{-,n}\downarrow\alpha,\quad r_{+,n}\uparrow\beta,\quad m(0)=M.
$$

$$
m(r_{\theta,n})=k_{\theta,n},\quad \sigma(r_{\theta,n})=s_{\theta,n}.
$$

Both sequences consist of isolated closed initial values. They approach the finite endpoints of the open real return domain, not an interior point. This is a **subsequence prescription**; other limit cycles may intervene.

## Theorem C — A complete infinite sequence on the real return domain

For any positive integers $k_n$ and real numbers $L_n>0$, there is a different construction with $(1,t,t^2,f)$ ECT on $[0,T]$, with both coefficients in its span, and with $f,A,B$ smooth on $[0,T]$ and real analytic on $[0,T)$, such that

$$
\begin{gathered}
\mathcal D=\mathbb R,\qquad m(0)=2,\qquad
\mathrm{Fix}(\Pi)=\lbrace 0\rbrace\cup\lbrace r_n:n\ge1\rbrace,\\
0<r_1<r_2<\cdots\to+\infty,\qquad r_n>L_n,\qquad
m(r_n)=k_n,\\
\sigma(r_n)=(-1)^{k_1+\cdots+k_n}.
\end{gathered}
$$

One equation realizes the **entire** list of nonzero fixed points; there are no negative or additional nonzero fixed points. The construction chooses their locations subject to the prescribed strict lower bounds, rather than prescribing the locations themselves. Here the coefficients are strictly increasing with distinct simple interior zeros, and $A$ is affine.

## What these results do and do not establish

- **Dimension versus degree.** In the polynomial finite prescription, $V$ varies with the data and the degree of $f$ may grow. None of these statements gives unlimited cycles in every fixed coefficient space or establishes a fixed-degree polynomial Abel bound of the classical Smale–Pugh type.
- **Polynomial versus smooth.** Theorem A concerns finite lists and polynomial coefficients. Theorems B and C each construct a single smooth-coefficient equation with infinitely many isolated cycles; they do not claim a single polynomial-coefficient equation with infinitely many cycles.
- **Abel versus planar polynomial systems.** A dimension-only obstruction for reduced Abel equations is not an asserted resolution of Hilbert's sixteenth problem for planar polynomial vector fields of fixed degree.

The general results are established analytically, not by finite numerical experiments.

## Sources of the open question

- J. Huang, R. Tian and Y. Zhao, *A Chebyshev criterion for at most two non-zero limit cycles in Abel equations*, Nonlinearity 39 (2026), 015030. [DOI](https://doi.org/10.1088/1361-6544/ae3b8f) · [arXiv:2506.14091v2](https://arxiv.org/abs/2506.14091v2), question after Theorem 4.
- J. Huang, R. Tian and Y. Zhao, *On the number of limit cycles in generalized Abel equations with coefficients having the Chebyshev property*, Canadian Journal of Mathematics, accepted manuscript (2026). [DOI](https://doi.org/10.4153/S0008414X26102867) · [arXiv:2608.15618v1](https://arxiv.org/abs/2608.15618v1), Problem 1.

## Reproducibility

The [complete archive](reproducibility.tar.gz) contains the modular LaTeX, standalone TeX, proof map and exact symbolic checks. It includes an independently isolating twelve-root rational example; the [computational guide](reproducibility/evidence/README.md) explains the scope of each computation. The proofs of arbitrary finite and infinite prescriptions are in the paper.

Download the three publication files and checksum file, then run:

    sha256sum -c SHA256SUMS
    tar -xzf reproducibility.tar.gz
    cd abel-mainline-a4-20261227
    make verify
    make reproduce

See [the reproduction instructions](reproducibility/README.md) for dependencies, optional calculations and byte-level validation. The expanded source archive is available in [reproducibility/](reproducibility/).

## Citation

Haibo Lu, *Limit cycles of Abel equations in Chebyshev spaces of dimension four and higher*, preprint, December 2026.

## Declaration of AI use and author responsibility

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

## License

The manuscript, its LaTeX source and original scholarly figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [PAPER-LICENSE.md](PAPER-LICENSE.md). The original Lean code is licensed under [Apache-2.0](LICENSE); see [license scope](LICENSE-SCOPE.md).

## Lean formalization

The four principal results (Theorems A, B, C and Corollary 3.3) have complete [Lean proofs](formalization/Solution.lean). The [formalization guide](formalization/README.md) describes the exact theorem correspondence, software scope, and local verification evidence. The [source manifest](formalization/LEAN-SOURCES.sha256) pins the proof, comparison statements and build inputs.



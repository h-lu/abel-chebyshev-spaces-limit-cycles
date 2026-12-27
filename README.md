# Limit cycles of Abel equations in Chebyshev spaces of dimension four and higher

**Haibo Lu** · Shanghai Institute of Technology, Shanghai, China

**Main result:** The sharp two-cycle bound in dimension three does not extend to a bound depending only on the dimension once the dimension reaches four. Every finite cycle configuration can be prescribed by choosing an appropriate polynomial coefficient space. With smooth coefficients, one equation can even have infinitely many isolated cycles.

[Read the paper (20 pages)](paper.pdf) · [LaTeX](paper.tex) · [Reproducibility archive](reproducibility.tar.gz) · [SHA-256 checksums](SHA256SUMS)

## Which question is answered?

The reduced Abel equation is

**x′ = A(t)x³ + B(t)x², &nbsp; 0 ≤ t ≤ T.**

A limit cycle means an isolated closed solution: the solution exists throughout [0,T] and its final value x(T) equals its initial value x(0). The order of the corresponding zero of the return displacement is its multiplicity. The time coefficients may have different values at the two endpoints.

Assume that A and B belong to the same d-dimensional extended Chebyshev (ET) space with a positive first generator. In such a space, every nonzero function has at most d − 1 zeros on [0,T), counted with multiplicity under the original criterion. An extended **complete** Chebyshev (ECT) basis satisfies the analogous bound for every initial segment of the basis.

Huang, Tian and Zhao proved that in dimension three there are at most **two nonzero limit cycles**, counted with multiplicity, and this bound is sharp. They asked whether the dimension alone still bounds the number in higher dimensions. Specifically, can dimension four already support arbitrarily many cycles?

**The answer is yes.** This paper constructs the four-dimensional common space spanned by 1, t, t², and f(t), with 1 as its positive first generator. It proves that no finite bound depending only on d exists for any fixed d ≥ 4. The constructed spaces even have the stronger ECT property on the entire closed interval [0,T].

## Main theorems and what each proves

| Result | Precise conclusion |
| --- | --- |
| **Theorem A — Exact finite prescription** | For any finite list of distinct nonzero real initial values, any positive multiplicities at those values, and any multiplicity at zero of at least two, choose a polynomial f and coefficients A and B in its four-dimensional ECT space. The prescribed list then gives **all** the nonzero closed initial values, with exactly the prescribed multiplicities. The space may vary with the list. |
| **Corollary 3.3 — Every fixed dimension d ≥ 4** | Extend the construction to an ECT polynomial space of any prescribed dimension d ≥ 4. Consequently, the number of simple nonzero cycles is unbounded as the coefficient space varies, even while its dimension remains fixed. |
| **Theorem B — Infinite sequences at finite boundaries** | Construct one smooth-coefficient Abel equation in a four-dimensional ECT space with a bounded return domain. Prescribed sequences of isolated cycles of both signs accumulate at the two endpoints, with prescribed orders and leading signs. Other closed solutions may occur. |
| **Theorem C — Complete infinite sequence at infinity** | Construct a different smooth-coefficient Abel equation in a four-dimensional ECT space, real analytic in time on [0,T), with return domain equal to the whole real line. Zero is double; all nonzero closed initial values are exactly one positive increasing sequence tending to infinity. Their multiplicities and strict lower bounds on their positions can be prescribed. The leading signs follow from the cumulative multiplicities. |

For example, Theorem A ensures that a polynomial-coefficient equation can be constructed with exactly three nonzero closed initial values −2, 1 and 3, having multiplicities 1, 2 and 3 respectively, and a double zero solution. The same theorem applies to arbitrarily long finite lists. This is an existence theorem for a suitably chosen space and equation, not a numerical claim about a particular preassigned polynomial.

## How this differs from the classical Smale–Pugh and Hilbert problems

The new bound concerns **dimension**, not polynomial degree. In the finite construction each prescribed list can require a different fourth polynomial f, and its degree is allowed to increase. Thus the result does **not** settle a cycle bound when the coefficient space is fixed in advance, or when the degrees of A and B in time are bounded in advance. Those fixed-degree questions in the classical polynomial Abel (Smale–Pugh) setting remain distinct. Likewise, it is not a claimed solution of the planar fixed-degree polynomial vector-field problem in Hilbert's sixteenth problem.

The two infinite-cycle results use **smooth** coefficients under the stated hypotheses; the paper does not assert infinitely many isolated cycles for one polynomial-coefficient equation. All general claims rely on analytical proofs, not merely finite numerical tests.

## Origin of the question

- J. Huang, R. Tian and Y. Zhao, *A Chebyshev criterion for at most two non-zero limit cycles in Abel equations*, Nonlinearity 39 (2026), 015030. [DOI](https://doi.org/10.1088/1361-6544/ae3b8f) · [arXiv:2506.14091v2](https://arxiv.org/abs/2506.14091v2), question after Theorem 4.
- J. Huang, R. Tian and Y. Zhao, *On the number of limit cycles in generalized Abel equations with coefficients having the Chebyshev property*, Canadian Journal of Mathematics, accepted manuscript (2026). [DOI](https://doi.org/10.4153/S0008414X26102867) · [arXiv:2608.15618v1](https://arxiv.org/abs/2608.15618v1), Problem 1.

## Reproducibility

The [complete archive](reproducibility.tar.gz) includes the modular LaTeX sources, standalone TeX, proof guide, exact symbolic checks and a reproducible twelve-root rational example. The [computational guide](reproducibility/evidence/README.md) identifies what each calculation verifies and its limitations. The proof of the general construction appears in the paper.

Download the three publication files and the checksum file, then run:

```sh
sha256sum -c SHA256SUMS
tar -xzf reproducibility.tar.gz
cd abel-mainline-a4-20261227
make verify
make reproduce
```

See the [reproduction instructions](reproducibility/README.md) for dependencies, byte comparisons and optional computations. The expanded archive is also provided in the repository under [reproducibility/](reproducibility/).

## Citation

Haibo Lu, *Limit cycles of Abel equations in Chebyshev spaces of dimension four and higher*, preprint, December 2026.

## Declaration of AI use and author responsibility

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

## License

The manuscript, its LaTeX source and original scholarly figures are made available under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE).

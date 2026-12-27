# Reading guide to the proofs

All locations refer to the [paper](../output/pdf/abel-mainline-a4.pdf) and [single-file source](../output/tex/abel-mainline-a4.tex). The [label index](NUMBERING.tsv) identifies the exact destinations. [SOURCE-LINES.tsv](SOURCE-LINES.tsv) converts the ranges to the modular files.

| Argument | Pages | Lines | Main dependency |
|---|---|---|---|
| Domain and matching | 3–4 | 271–388 | Proposition 2.1 and (2.1) give the two additional orders at zero. Figure 1 and (2.2)–(2.3) distinguish the directions and the range condition for inward matching. |
| Theorem A | 2, 5–7 | 131–150, 389–633 | The positive remainder (3.3) controls exact orders. The implicit function theorem applies on compact intervals. Lemma 3.2 excludes both kinds of escape for the actual return. The coefficient geometry is required for \(N\ge1\). |
| Corollary 3.3 | 7–8 | 635–667 | After fixing \(d=n+1>4\), choose the fourth polynomial close to \(t^3\) in \(C^n\), then append the higher powers. Positive initial Wronskians and Rolle's theorem preserve the extended complete Chebyshev property. The equation stays the same. |
| Theorem B | 3, 8–12 | 210–224, 668–1113 | Equations (4.6)–(4.7) rescale a new insertion. The table on p. 9 and (4.10)–(4.11a) locate the earlier nodes. Lemmas 4.1 and 4.2 give the variations and the insertion. Section 4.6 passes to the limit and computes the leading signs and the order at the origin. |
| Theorem C, initial equation | 3, 13–15 | 229–242, 1114–1340 | Equations (5.3)–(5.8) give the extension at the singular end, the even coefficient conditions and the full return domain. The sign calculation (5.11) separates the branches in Lemma 5.1. |
| Theorem C, insertion and limit | 15–19 | 1341–1737 | Lemma 6.1 counts the zeros of \(H(z)=bz^m+cI(z)\). In particular \(I(1)=-b/c\ne0\). The limit (6.4) uses the variable density \(p\) and equals \(H(\xi^2)\) at \(p_*\). At positive scale the finite constraints (6.4a) are solved first with smooth functions and then with polynomials. Step 5 of Lemma 6.2 and §6.3 supply the separate exclusions at each stage and in the limit. |

### Sources for the comparisons in §1

The numbers refer to the [bibliography](../paper/references.tex). For [4] use arXiv:2506.14091v2, §1, Theorem 1 and the question following Theorem 4. The highest index \(n\) gives \(d=n+1\). The proof of Proposition 8 in [4] explains the weak sign in dimension three. The application of [1, Theorem A] is restricted to smooth coefficients with a nonzero combination of constant weak sign.

For [5] use arXiv:2608.15618v1. Problem 1 counts distinct zeros in the Chebyshev condition. Equation (5) treats normalization. Lemma 3.2 gives a first variation for the powers \(2,3\). Theorem 2.1(iii) uses an additional hypothesis on the ordered even parts. The triple retained in §3.2 violates its three-function bound for \(N\ge4\). The first variation and the full nonlinear return play different roles in the proof.

Reference [2] supplies background on the integral kernel. The historical lower bound with increasing polynomial degrees in [6] is recalled in [4, §1, after (2)]. The comparison with [3, Theorem 6.1] concerns complex continuation along paths that may vary with the solution. Every closed solution here traverses the same real interval.

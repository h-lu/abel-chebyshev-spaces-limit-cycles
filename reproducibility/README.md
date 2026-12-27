# Limit cycles of Abel equations in Chebyshev spaces of dimension four and higher

Haibo Lu · Shanghai Institute of Technology, Shanghai, China

[English paper, 20 A4 pages](output/pdf/abel-mainline-a4.pdf) · [Self-contained LaTeX](output/tex/abel-mainline-a4.tex) · [Modular LaTeX](paper/main.tex) · [Proof guide](notes/PROOF-MAP.md) · [Computations](evidence/README.md)

For \(x'=A(t)x^3+B(t)x^2\) on \([0,T]\), a limit cycle is an isolated solution defined throughout the interval with \(x(T)=x(0)\). The coefficients may have different values at the endpoints. Multiplicity refers to the order of the zero of the return displacement as a function of the initial value.

| Result | Choice of equation and conclusion |
|---|---|
| A · pp. 2, 5–7 | For each finite list of distinct nonzero real numbers, choose a fourth polynomial \(f\) alongside \(1,t,t^2\) and coefficients in their span. The list is complete, with arbitrary positive multiplicities and any order \(m_0\ge2\) at zero. The bound \(\deg f\le\max(3,2N-2)\), \(N=m_0-2+\sum_i m_i\), depends on the data. |
| Corollary 3.3 · pp. 7–8 | For each fixed \(d\ge4\) the number of simple nonzero cycles is unbounded as the \(d\)-dimensional polynomial space varies. The basis is extended complete Chebyshev on \([0,T]\) with first generator \(1\). Counts in a preassigned space or at fixed bounds on the degrees of \(A,B\) in \(t\) are separate questions. |
| B · pp. 3, 8–12 | In dimension four, one smooth equation for the chosen data has prescribed subsequences of cycles of both signs tending to the two ends of a bounded return domain. Prescribe their orders, leading signs and the order \(M\ge2\) at zero. Additional cycles are allowed. |
| C · pp. 3, 13–19 | A different smooth equation in dimension four is real analytic in time on \([0,T)\) and has return domain \(\mathbb R\). Zero is double. All other fixed points form one positive increasing sequence \(r_n\to+\infty\). The orders \(k_n\) and strict lower bounds \(r_n>L_n>0\) are given. The construction selects \(r_n\), and the leading signs are \((-1)^{k_1+\cdots+k_n}\). |

## Rebuild from the archive

From the directory containing the downloaded archive, check its digest against the supplied SHA-256 and run

```sh
set -eu
tar -xzf abel-mainline-a4-20261227.tar.gz
cd abel-mainline-a4-20261227
make verify
make reproduce
```

The target `make reproduce` restores a fresh tree below `.work/`. It sets aside the supplied PDF, single-file TeX and both maps in that tree. It rebuilds them, checks the modular and single-file PDFs byte for byte, tests navigation and text extraction, compares the figure in color and grayscale, verifies the mathematical files by hash and repacks the tree. With an extracted tree alone it uses a deterministic in-memory archive as the initial byte stream. Compare the printed archive hash with the supplied digest. With a copy in `archive/` it reads that archive directly. The mathematical programs described under “Optional calculations” run separately.

The 11pt A4 document has a 154 × 247 mm text block with 28 mm side margins and 25 mm top and bottom margins. Running heads and the first page number sit in the margins.

For ordinary typesetting, GNU Make, latexmk, pdfLaTeX, AMS packages, geometry, Latin Modern, mathtools, microtype, TikZ and hyperref suffice. The self-contained TeX file includes [Figure 1](figures/matching.tex) and the bibliography. It can also be compiled alone with `latexmk -norc -pdf abel-mainline-a4.tex`. Use the commands below at the extracted root for deterministic builds and the source checks.

```sh
set -eu
make pdf
make source
make standalone
make inspect
make verify
make archive
```

`make archive` verifies the manifest and writes the tarball to `archive/`. The archive has a fixed list of 36 payloads plus [SHA256SUMS](SHA256SUMS). The [source map](notes/SOURCE-LINES.tsv) uses inclusive one-based lines. The [numbering table](notes/NUMBERING.tsv) associates the 70 LaTeX labels with numbers, pages, PDF destinations and lines.

### Environment for byte comparisons

The recorded build used Linux, GNU Make 4.4.1, TeX Live 2025/Debian, pdfTeX 1.40.28, latexmk 4.87, CPython 3.14.4, pypdf 6.18.0, Poppler 26.01.0 and Ghostscript 10.06.0. The shell commands also use `sha256sum` and `cmp`. The [Makefile](Makefile) sets `TZ=UTC`, `SOURCE_DATE_EPOCH=1798243200` and `FORCE_SOURCE_DATE=1`. The timestamp is fixed for reproducibility. [Recorded inputs](evidence/build-inputs.txt) include the two typesetting tools, 194 external files excluding site configuration, the nine project sources and the PDF. Other installations can differ in fonts, line breaks, PDF encoding, extraction or compression. The exact comparison uses the recorded environment.

```text
b06df51d196786315484ef08182b8756520b599dd6b88e7a0e43e1af05d854c2  output/pdf/abel-mainline-a4.pdf
84e06db6e3f7dfe0938c489ef9feeba5b8bea94001b783a596d683dc8cf74504  output/tex/abel-mainline-a4.tex
```

## Optional calculations

All commands start at the extracted root. The symbolic checks use SymPy 1.14.0. The two example programs [prescribed.py](evidence/source/prescribed.py) and [structure.py](evidence/source/structure.py) share [rational.py](evidence/source/rational.py). In copied usage examples replace `scripts/prescribed.py` with `evidence/source/prescribed.py`. “Appendix C” and “Section 12” in the programs refer to a longer work. This paper ends at §6. The [standalone proof of the default rational example](evidence/rational-example.md) and [its exact data](evidence/data/prescribed.txt) give twelve isolating intervals, six of each sign, and a double origin. The interval centers are reference points. Theorem A's exact prescription of positions and multiplicities uses the analytic argument in §3.

```sh
python3 -B evidence/source/prescribed.py
python3 -B evidence/source/structure.py
python3 -B tools/check_identities.py
python3 -B tools/check_changes.py
make scales
```

The [computation guide](evidence/README.md) gives the output comparisons, the three command-line examples with current paths, and the limits of each calculation. The paper proves the general results analytically.

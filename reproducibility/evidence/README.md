# Computations and their scope

Run every command below from the **package root**, the directory containing `Makefile`. The paper ends at §6. The default rational example is a separate supplement with its [own proof](rational-example.md) and [exact coefficients and brackets](data/prescribed.txt).

## Paths used by the programs

| Text in a program | Where to look in this package |
|---|---|
| `scripts/prescribed.py` in the [usage examples](source/prescribed.py) | Use `python3 -B evidence/source/prescribed.py`. The three examples with current paths are below. |
| Appendix C, including the note in `compact_bounds` | [The twelve-root example](rational-example.md) supplies the compact estimates, both exterior exclusions and the coefficient geometry for the default input. “Normalized displacement” is \(F_\varepsilon\) in that proof. With a change of units, the program uses the scaled coordinate. |
| Sections 4, 5 and 12 in [structure.py](source/structure.py) | The computations used here concern §§4 and 5 of the paper. Section 12 refers to a separate calculation in a longer work. Only lines 1–6 of [structure.txt](data/structure.txt) concern this paper. |
| `from rational import ...` | [rational.py](source/rational.py) is beside both programs. Python finds it when the indicated files are run directly. |
| `from bundle import require` | [bundle.py](../tools/bundle.py) is beside the two algebra scripts. Only its check for a failed condition is imported. |

### Default example and optional inputs

The original recorded run of the two default programs used CPython 3.14.4 and finished on 26 December 2026 at 22:10:34 JST. This package preserves the program files, the shared rational arithmetic and the complete default outputs. The [manifest](../SHA256SUMS) identifies their bytes. The commands below suffice to reproduce them from this directory tree.

In the default example the coefficient \(A\) has degree 22, \(B\) is affine and \(\gamma=1\). Lines 4–5 of the data give integer numerators over \(2^{128}\) for \(b\) and the coefficients of the monic polynomial \(p\) in increasing powers. Each of the twelve intervals of radius \(1/1536\) about \(\pm j/8\), \(1\le j\le6\), contains one simple root in its interior. Zero is double. The proof uses the margins from the rounded parameters to exclude any further roots on the actual return domain.

The following examples exercise other input modes. Their outputs depend on the chosen data.

```sh
python3 -B evidence/source/prescribed.py --per-sign 2
python3 -B evidence/source/prescribed.py --nodes -2 1/7 5/2 --radius 1/1000
python3 -B evidence/source/prescribed.py --intervals -3/4:-1/4 1/3:2/3 5:6
```

`--per-sign` chooses equal counts on both sides. `--nodes` takes distinct nonzero rational centers and `--radius` caps the bracket radius in the original units. `--intervals` takes disjoint open rational intervals away from zero. The program uses their midpoints and restricts the bracket radii. In all modes the output specifies isolating intervals. A center need not be a root. The attached proof specializes the estimates to the default case. The exact interpolation of arbitrary locations and orders in Theorem A, and the two infinite constructions, have analytic proofs in the paper.

### Reproduce the recorded outputs

The two programs under `evidence/source/` use the Python standard library. The algebra scripts additionally use SymPy. Every default command below writes to a new temporary file under `.work/`. A silent `cmp` indicates byte agreement. These commands are optional and separate from `make reproduce`.

```sh
set -eu
mkdir -p .work
out=$(mktemp -d .work/examples.XXXXXXXX)
python3 -B evidence/source/prescribed.py > "$out/prescribed.txt"
cmp "$out/prescribed.txt" evidence/data/prescribed.txt
python3 -B evidence/source/structure.py > "$out/structure.txt"
cmp "$out/structure.txt" evidence/data/structure.txt
python3 -B tools/check_identities.py > "$out/identities.txt"
cmp "$out/identities.txt" evidence/identities.txt
python3 -B tools/check_changes.py > "$out/changes.txt"
cmp "$out/changes.txt" evidence/changes.txt
```

| Source and output | Mathematical scope |
|---|---|
| [prescribed.py](source/prescribed.py) · [prescribed.txt](data/prescribed.txt) | Rational moment equations, rounding and inequalities for the example. The [supplement](rational-example.md) derives the analytic bounds used in the count. |
| [structure.py](source/structure.py) · [structure.txt](data/structure.txt) | Lines 16–101 of the code use \(\mathbb Q(\sqrt2)\) and scaled constants to check both series through order 18 and the signed relation. There are 37 exponents among 38 rows. Lines 103–132 check the \(m=9\) seed, with the Rodrigues coefficients multiplied by \(2^9\), nine vanishing moments, \(L(x^9)/\pi=6891885/2048\) and the ratio \(418/41\). Lines 7–9 of the output concern ordered integrals and an additional coefficient calculation outside A–C. |
| [check_identities.py](../tools/check_identities.py) · [identities.txt](identities.txt) | Center, first variation, offset, terminal coordinate, conjugacy through \(M=3,\ldots,9\) and finite models of the interpolation rows. In its expression for \(J\), the program's argument `w` corresponds to the **original** coordinate \(\omega\) of §4.6. Its local transition takes argument \(\rho\omega\). |
| [check_changes.py](../tools/check_changes.py) · [changes.txt](changes.txt) | Finite algebra for the extension of the coefficient space, signs, variations, jets of \(H,I\), scaling, Laplace differentiation and the forward difference integral. Its samples are listed in the output. |
| [check_scales.py](../tools/check_scales.py) · [scales.txt](scales.txt) | Run `make scales` for the two signed coordinates, the norm exponent and exact finite checks of the sampling grid, mean and variance. |

[Build inputs](build-inputs.txt), [PDF checks](document.txt) and the [file manifest](../SHA256SUMS) cover the document and deposited bytes. The mathematical checks above do not establish independence at all orders, nonlinear solvability, exhaustion in a limit or smoothness of a limiting equation.

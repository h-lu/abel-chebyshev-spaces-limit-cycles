# Lean formalization of Abel equations in Chebyshev spaces

This independent Lean proof develops the four principal results of Haibo Lu's [paper](../paper.pdf), using the frozen statement and exact original mathematical definitions. All four results have complete proofs. See the [formal proof entry point](Solution.lean) and [proof guide](PROOF-GUIDE.md).

| Paper result | Lean theorem |
| --- | --- |
| Theorem A, finite exact prescription (including multiplicity and coefficient geometry) | `AbelChebyshev.theoremA` |
| Theorem B, smooth coefficient functions with two infinite sequences and bounded return domain | `AbelChebyshev.theoremB` |
| Theorem C, entire real return domain and an exhaustive unbounded sequence with prescribed multiplicities and signs | `AbelChebyshev.theoremC` |
| Corollary 3.3, every fixed dimension at least four with the polynomial coefficient space allowed to vary | `AbelChebyshev.corollary33` |

The proof establishes each statement in the actual ODE, not merely a finite collection of examples. It includes 176 principal Lean modules, and a separate companion deriving seven additional consequences of the general return-map theory. The original challenge is `Challenge.lean` (the intentionally proof-free comparison input); `Expected.lean` is its proposition-definition mirror. Neither enters the proof dependency graph. The only axioms in the four proofs are `propext`, `Classical.choice` and `Quot.sound`.

## Verification

Two complete clean local compilations with the pinned Lean 4.36.0 and Mathlib revisions succeeded. Each ran 176 individual kernel replays, a fresh replay of the main proof, exact expression comparison of the four theorem types and all 26 shared definitions, and separate LeanChecker, Con-Ron and NanoDa checks of the actual exported proof terms. The dependency and axiom audit is in [evidence](evidence). These are local verification records; The GitHub Actions badge reports the official Palomar full mechanical comparison of the four statements.

With Elan installed, from this directory:

```sh
sha256sum -c LEAN-SOURCES.sha256
lake exe cache get
lake build
lake env lean --run LocalEvidence.lean
```

The last step checks separate environments for the exact frozen proposition definitions and the final solution, including proof-dependency axioms and absence of placeholder or nonlogical proof dependencies. The pinned external packages are downloaded by Lake and retain their own licenses.

The original Lean code is licensed under [Apache-2.0](../LICENSE). The paper, its source and original scholarly figures retain their existing [CC BY 4.0 notice](../PAPER-LICENSE.md).

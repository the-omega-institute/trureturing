# Suil O’s Section 4 question is refuted

## Abstract

A punctured binary cube refutes the proposed classification of connected graphs with a zero middle distance eigenvalue and unequal transmissions.

**Definition 1.1 (The proposed two-graph classification).**

$$claim \Leftrightarrow (\forall V \in \operatorname{Type}\left(\right),\; [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; (\operatorname{Connected}\left(G\right)) \Rightarrow ((\exists a \in \mathbb{R},\; \exists b \in \mathbb{R},\; (a<0) \land ((0<b) \land (\operatorname{spectrum}\left(\mathbb{R}, D\left(G\right)\right) = \{0, a, b\}))) \Rightarrow ((\exists x \in V,\; \exists y \in V,\; \tau{G}\left(x\right) \neq \tau{G}\left(y\right)) \Rightarrow ((\operatorname{Nonempty}\left(\operatorname{GraphIso}\left(G, G_{36}\right)\right)) \lor (\operatorname{Nonempty}\left(\operatorname{GraphIso}\left(G, G_{55}\right)\right))))))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.claim` (`✓ std3`).

*Citation.* Suil O (2026). *Graphs with three distinct distance eigenvalues, one of which is zero*. DOI: [10.48550/arXiv.2611.00126](https://doi.org/10.48550/arXiv.2611.00126). URL: <https://arxiv.org/abs/2611.00126v1>.

*Commentary.*

Section 4, printed page 10, asks whether every finite connected simple graph with exactly three distinct distance eigenvalues, middle eigenvalue zero, and unequal transmissions is isomorphic to G₃₆ or G₅₅. The real distance matrix D uses shortest-path edge counts, and transmission τ is its row sum. The named graphs are the switches of the six-by-six lattice graph along a column and of the triangular graph on eleven points along the pairs through one point.

**Theorem 1.2 (A counterexample from the binary cube).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/suil-o-2026-nonregular-distance-spectrum` (refuted) by `D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"suil-o-2026-nonregular-distance-spectrum","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Suil O (2026). *Graphs with three distinct distance eigenvalues, one of which is zero*. DOI: [10.48550/arXiv.2611.00126](https://doi.org/10.48550/arXiv.2611.00126). URL: <https://arxiv.org/abs/2611.00126v1>.

*Commentary.*

Delete selected free affine orbits of the even zero-sum binary code on the 256 field coordinates, at weights 118, 120, and 122. Character averaging and a bound on words fixed by nonidentity affine maps supply the required orbits. The deleted words have pairwise Hamming distance at least four, so every pair of surviving vertices still has a Hamming geodesic. Affine symmetry fixes the column sums and off-diagonal products of the surviving sign matrix. A rank-one shift of the compressed distance operator yields eigenvalues −c, 0, and 256c with multiplicities 256, n − 257, and 1, respectively, for c > 0 and n > 257. Surviving words of different weights have unequal transmissions, and the order excludes both named graphs.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/Refutation.result`

# The total orientation chromatic quasisymmetric-function symmetry conjecture fails

## Abstract

Attaching one pendant leaf to each of two adjacent vertices of every cycle C_m with m≥4 gives a cactus whose two exchanged monomials have q-linear coefficients differing by exactly 2.

**Definition 1.1 (The degree-one consequence of Conjecture 3.14).**

$$\forall m \in \mathbb{N},\; m \ge 4 \Rightarrow \mathrm{coeff}(1,\mathrm{paperQ}((m-4),1,\mathrm{lastColor}((m-4)))) = \mathrm{coeff}(1,\mathrm{paperQ}((m-4),0,\mathrm{lastColor}((m-4))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Colmenarejo; Ian Klein (2026). *The Total Chromatic Quasisymmetric Functions of a Graph*. DOI: [10.48550/arXiv.2601.23170](https://doi.org/10.48550/arXiv.2601.23170). URL: <https://arxiv.org/abs/2601.23170v2>.

*Commentary.*

For each m≥4, take the simple graph obtained from the cycle C_m by attaching one pendant leaf at each of two adjacent cycle vertices. It is a cactus in the paper's sense because it has one simple cycle, so no two simple cycles share an edge. The coloring is a map from vertices to positive integers and is proper when adjacent vertices receive different colors. An orientation is acyclic when its directed relation has no nonempty directed closed walk. For each acyclic orientation γ and proper coloring κ, ascγ(κ) counts oriented edges whose tail color is smaller than their head color.

The two monomials use every color 1 through m once, with the extra occurrences at colors 2 and m or at colors 1 and m. Claim is the q-linear equality forced by symmetry after exchanging x₁ and x₂ for every m in this registered family.

**Theorem 1.2 (Uniform exact refutation).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Colmenarejo; Ian Klein (2026). *The Total Chromatic Quasisymmetric Functions of a Graph*. DOI: [10.48550/arXiv.2601.23170](https://doi.org/10.48550/arXiv.2601.23170). URL: <https://arxiv.org/abs/2601.23170v2>.

*Commentary.*

Write m=n+4. The cycle and pendant-edge model is represented with zero-based Fin colors and Bool orientations, then related to the paper's positive-integer colorings and graph orientations by compiled bijections. All-orientation pairs are exchanged by the color transposition 0↔1. The forbidden consistently directed cycle counts are 4m−8 for the nonconsecutive extra colors 2,m and 4m−6 for the consecutive extra colors 1,m. The difference of the two allowed counts is therefore 2 for every n≥0.

Acyclicity is proved equivalent to excluding a consistently directed cycle. Mathlib's Walk.IsCycle is used directly, and every simple cycle has exactly the indexed cycle edges, so the cactus condition and the original acyclic-orientation notion are represented explicitly. The positive-color bijection preserves properness, multiplicities, orientations and ascent counts. Extracting coefficient 1 of the polynomial sum identifies the q-linear coefficients with the degree-one pair counts.

The lemma uniform_q_linear_difference gives the exact identity for every cycle length n+4. The proof of result calls uniform_q_linear_difference 0 directly to contradict the equality at m=4.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCactusRefutation.result`

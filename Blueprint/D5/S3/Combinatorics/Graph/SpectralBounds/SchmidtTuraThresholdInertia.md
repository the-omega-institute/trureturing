# Positive distance eigenvalues of two-level threshold graphs

## Abstract

The fifteen signatures in Conjecture 8.3 characterize two or more positive distance eigenvalues for every two-level threshold graph.

**Definition 1.1 (Vertices in creation order).**

$$\operatorname{Vertex}\left(a, b, c, d\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

The vertex type is the disjoint union of four ordered cells of sizes a, b, c and d. The first and third cells add isolated vertices, and the second and fourth add dominating vertices.

**Definition 1.2 (Graph distance matrix).**

$$\operatorname{distanceMatrix}\left(a, b, c, d\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.distanceMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

The entry is the ordinary graph distance between the two indexed vertices, cast to the reals. The last cell is nonempty for every signature in the theorem so the graph is connected.

**Definition 1.3 (Two positive eigenvalues).**

$$\operatorname{TwoPositive}\left(a, b, c, d\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.TwoPositive` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Two distinct indices of the Hermitian eigenvalue family have strictly positive eigenvalues. The indices count multiplicity.

**Definition 1.4 (Entrywise domination).**

$$\operatorname{Listed}\left(a, b, c, d\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.Listed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

The four sizes dominate one of the fifteen patterns of Conjecture 8.3. The comparison with one in a coordinate follows from positivity. The patterns are (1,1,1,9), (1,1,2,4), (1,1,3,3), (1,2,1,7), (1,3,1,6), (1,5,1,5), (2,1,1,5), (3,1,1,3), (3,3,1,1), (4,2,1,1), (5,1,1,2), (5,1,5,1), (6,1,3,1), (7,1,2,1), and (9,1,1,1).

**Theorem 1.5 (The complete two-level classification).**

$$\forall (a : \mathbb{N}), \forall (b : \mathbb{N}), \forall (c : \mathbb{N}), \forall (d : \mathbb{N}), 0 < a \Rightarrow \left(0 < b \Rightarrow \left(0 < c \Rightarrow \left(0 < d \Rightarrow \left(\operatorname{TwoPositive}\left(a, b, c, d\right) \Leftrightarrow \operatorname{Listed}\left(a, b, c, d\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed` (`✓ std3`). ∎

*Resolves.* `Problems/schmidt-tura-threshold-distance-inertia` (proved) by `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"schmidt-tura-threshold-distance-inertia","declaration_gid":"D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Take the sums in the four vertex cells and then their cumulative sums. The zero-sum directions within each cell contribute a negative quadratic form. The reduced form has diagonal signs 1, −1, 1, 1 and subtracts four squared consecutive differences with coefficients 2/a, 1/b, 2/c and 1/d.

The reduced form is pointwise nondecreasing in each cell size. Eleven coordinate boxes cover the signatures outside the upward closure of the fifteen listed patterns. For an unbounded coordinate, set its reciprocal to zero in the upper comparison form. For each upper comparison form, the square decomposition gives a hyperplane on which the form is nonpositive. Every two-dimensional plane meets that hyperplane in a nonzero vector. At each listed pattern, the proof exhibits a plane on which the form is strictly positive away from zero. The cellwise constant lift realizes the reduced form in the distance quadratic form.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.Listed`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.TwoPositive`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.distanceMatrix`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed`

# Cyclotomic magnitude of real central arrangements

## Abstract

Two real central arrangements refute the cyclotomic equivalences of Koizumi and Liu.

Koizumi and Liu, arXiv:2604.03718v5, Conjecture 7.1(1)–(2), printed p. 28, predict a cyclotomic factor of the reduced magnitude denominator exactly when the tope graph fails to be vertex-transitive. These are also Liu's Conjecture 5.1(1)–(2) in v1, printed p. 18.

**Definition 1.1 (Real central arrangements).**

Lean statement: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.CentralArrangement`

*Formalization.* `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.CentralArrangement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Junnosuke Koizumi; Ye Liu (2026). *Magnitude homology of real hyperplane arrangements*. DOI: [10.48550/arXiv.2604.03718](https://doi.org/10.48550/arXiv.2604.03718). URL: <https://arxiv.org/abs/2604.03718v5>.

*Commentary.*

Each index selects a nonzero real linear form in finite real coordinate space. Their kernels are pairwise distinct. The rank is the dimension of the image of the map evaluating all the forms, equivalently the codimension of the common kernel. The arrangement size is the cardinality of the form index type.

**Definition 1.2 (Chambers and common facets).**

Lean statement: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.topeGraph`

*Formalization.* `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.topeGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Junnosuke Koizumi; Ye Liu (2026). *Magnitude homology of real hyperplane arrangements*. DOI: [10.48550/arXiv.2604.03718](https://doi.org/10.48550/arXiv.2604.03718). URL: <https://arxiv.org/abs/2604.03718v5>.

*Commentary.*

A vertex labels a nonempty strict sign cell. Its convexity makes it connected, and continuous evaluation of each form keeps its sign constant on connected subsets of the complement. This identifies the cells with the connected components. Two distinct cells are adjacent when their common closure has nonempty relative interior in a supporting hyperplane. One sign change gives a point in that hyperplane with every other inequality strict by interpolating between chamber points. An additional sign disagreement confines the intersection to a proper linear subspace of that hyperplane, which has empty relative interior.

**Definition 1.3 (Magnitude over the rational function field).**

Lean statement: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.magnitude`

*Formalization.* `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.magnitude` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Junnosuke Koizumi; Ye Liu (2026). *Magnitude homology of real hyperplane arrangements*. DOI: [10.48550/arXiv.2604.03718](https://doi.org/10.48550/arXiv.2604.03718). URL: <https://arxiv.org/abs/2604.03718v5>.

*Commentary.*

The similarity matrix has entry q raised to the shortest-walk distance, and zero for unreachable pairs. Evaluation at zero yields the identity, so the determinant is nonzero over the rational function field. Magnitude is the sum of the entries of the inverse. Equivalently it sums the unique weighting whose similarity-matrix product is the all-ones vector.

**Definition 1.4 (The odd-rank clause).**

Lean statement: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.oddClaim`

*Formalization.* `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.oddClaim` (`✓ std3`).

*Citation.* Junnosuke Koizumi; Ye Liu (2026). *Magnitude homology of real hyperplane arrangements*. DOI: [10.48550/arXiv.2604.03718](https://doi.org/10.48550/arXiv.2604.03718). URL: <https://arxiv.org/abs/2604.03718v5>.

*Commentary.*

For every real central arrangement of rank r at least three with r odd, the tope graph fails to be vertex-transitive if and only if the cyclotomic polynomial of index twice the arrangement size divides the reduced denominator.

**Definition 1.5 (The even-rank clause).**

Lean statement: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.evenClaim`

*Formalization.* `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.evenClaim` (`✓ std3`).

*Citation.* Junnosuke Koizumi; Ye Liu (2026). *Magnitude homology of real hyperplane arrangements*. DOI: [10.48550/arXiv.2604.03718](https://doi.org/10.48550/arXiv.2604.03718). URL: <https://arxiv.org/abs/2604.03718v5>.

*Commentary.*

For every real central arrangement of rank r at least four with r even, the tope graph fails to be vertex-transitive if and only if the cyclotomic polynomial indexed by the arrangement size divides the reduced denominator.

**Definition 1.6 (Disjunction of the universal clauses).**

$$claim\iff oddClaim\lor evenClaim$$

*Formalization.* `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Junnosuke Koizumi; Ye Liu (2026). *Magnitude homology of real hyperplane arrangements*. DOI: [10.48550/arXiv.2604.03718](https://doi.org/10.48550/arXiv.2604.03718). URL: <https://arxiv.org/abs/2604.03718v5>.

*Commentary.*

This disjunction would hold if either universal equivalence held.

**Theorem 1.7 (Refutation of both equivalences).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/koizumi-liu-2026-cyclotomic-magnitude-45729` (refuted) by `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"koizumi-liu-2026-cyclotomic-magnitude-45729","declaration_gid":"D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Junnosuke Koizumi; Ye Liu (2026). *Magnitude homology of real hyperplane arrangements*. DOI: [10.48550/arXiv.2604.03718](https://doi.org/10.48550/arXiv.2604.03718). URL: <https://arxiv.org/abs/2604.03718v5>.

*Commentary.*

Use the forms x₁, x₂, x₃, −x₁−x₂−x₃, y₁, …, yₜ. They give t+4 hyperplanes and rank t+3. A nonempty proper subset S of the first four indices is realized by assigning 4−|S| to its slots and −|S| to the others. The four values sum to zero. The remaining signs are independent. Shortest walks count Hamming disagreements in both factors. A vertex with one positive slot among the first four has base degree three, and a vertex with two has base degree four. Both gain the same cube degree.

Grouping the fourteen base columns by positive-set sizes {1,3} and {2} gives the row pairs (1+6q²+q⁴, 3q+3q³) and (4q+4q³, 1+4q²+q⁴). Multiplying by the numerator weights (1−q+q², 1−2q+q²) gives (1+q)²(1+q⁴) in each row. The cube contributes a row factor (1+q)ᵗ and 2ᵗ copies of each base weight. The resulting magnitude is 2ᵗ(14−20q+14q²)/((1+q)ᵗ⁺²(1+q⁴)).

Every root of the reduced denominator is a root of the displayed denominator, so its eighth power is one. At t=2, rank five and six hyperplanes require index twelve. At t=1, rank four and five hyperplanes require index five. A primitive root of either order has eighth power different from one. Each example refutes the implication from failure of vertex transitivity to divisibility.

Example 2.27 of v5 identifies the base tope graph, Example A.2 gives its magnitude, and Proposition 3.4 gives direct-sum multiplicativity. Theorem 3.3 relates poles to the Varchenko determinant. Koizumi's arXiv:2607.11863 and arXiv:2609.07977 give related results on tope graphs and magnitude, including resolutions of other clauses.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.CentralArrangement`
- Truth anchor: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.evenClaim`
- Truth anchor: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.magnitude`
- Truth anchor: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.oddClaim`
- Truth anchor: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.topeGraph`
- Dependency: [D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/CubicContactDistance](../../Graph/HypercubeCritical/ComponentBoundary/Placement/CubicContactDistance.md)

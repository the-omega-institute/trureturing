# Degree-monotone paths and the distinct-part benchmark

## Abstract

A 49-vertex connected graph with 1024 edges exceeds the distinct-part benchmark of 1021.

**Definition 1.1 (Degree-monotone path order).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.HasDegreeMonotonePathBound`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.HasDegreeMonotonePathBound` (`✓ std3`).

*Citation.* Yair Caro and Zsolt Tuza (2026). *The Albertson–Turán problem and degree-monotone paths*. DOI: [10.48550/arXiv.2612.16388](https://doi.org/10.48550/arXiv.2612.16388). URL: <https://arxiv.org/abs/2612.16388v1>.

*Commentary.*

A simple path has no repeated vertices. Compare the ambient degrees at every adjacent step, using weak inequalities in either direction. The order is the length of the walk's vertex list.

**Definition 1.2 (Distinct positive part sizes).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.ValidParts`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.ValidParts` (`✓ std3`).

*Citation.* Yair Caro and Zsolt Tuza (2026). *The Albertson–Turán problem and degree-monotone paths*. DOI: [10.48550/arXiv.2612.16388](https://doi.org/10.48550/arXiv.2612.16388). URL: <https://arxiv.org/abs/2612.16388v1>.

*Commentary.*

An admissible list has length r, sum n, strictly increasing entries and a positive first entry whenever the list is nonempty.

**Definition 1.3 (Edge count by subtraction).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.totalMinusWithin`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.totalMinusWithin` (`✓ std3`).

*Citation.* Yair Caro and Zsolt Tuza (2026). *The Albertson–Turán problem and degree-monotone paths*. DOI: [10.48550/arXiv.2612.16388](https://doi.org/10.48550/arXiv.2612.16388). URL: <https://arxiv.org/abs/2612.16388v1>.

*Commentary.*

Caro and Tuza count all unordered pairs of vertices and subtract the sum of the unordered pairs within each part.

**Definition 1.4 (Graph edge counts).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.graphEdgeCounts`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.graphEdgeCounts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the edge counts on all simple graphs on Fin n satisfying the ambient-degree path bound and the specified graph condition. The uses below take all graphs or require connectedness.

**Definition 1.5 (Benchmark edge counts).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.distinctPartEdgeCounts`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.distinctPartEdgeCounts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the values of the specified edge-count formula over all admissible lists of part sizes.

**Definition 1.6 (Caro and Tuza, Section 6(1)).**

$$\forall r \in \mathbb{N},\; \forall n \in \mathbb{N},\; 2 \le r \Rightarrow \left(binom\left(r + 1, 2\right) \le n \Rightarrow \left(\exists m \in \mathbb{N},\; IsGreatest\left(graphEdgeCounts\left(n, r, TrueCondition\right), m\right) \land IsGreatest\left(distinctPartEdgeCounts\left(n, r, totalMinusWithin\left(n\right)\right), m\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.caroTuzaClaim` (`✓ std3`).

*Citation.* Yair Caro and Zsolt Tuza (2026). *The Albertson–Turán problem and degree-monotone paths*. DOI: [10.48550/arXiv.2612.16388](https://doi.org/10.48550/arXiv.2612.16388). URL: <https://arxiv.org/abs/2612.16388v1>.

*Commentary.*

For each r at least two and each n at or above the triangular threshold, the greatest edge count over graphs with path order at most r is proposed to equal the greatest benchmark count. Their notation is g for the graph extremum and f for the benchmark.

**Definition 1.7 (Caro, Lauri, and Zarb, Section 5).**

$$\forall k \in \mathbb{N},\; \forall n \in \mathbb{N},\; 3 \le k \Rightarrow \left(\frac{(k-1)(k + 2)}{2} \le n \Rightarrow \left(\exists m \in \mathbb{N},\; IsGreatest\left(graphEdgeCounts\left(n, k-1, Connected\right), m\right) \land IsGreatest\left(distinctPartEdgeCounts\left(n, k-1, edgeCount\right), m\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.caroLauriZarbClaim` (`✓ std3`).

*Citation.* Yair Caro, Josef Lauri, and Christina Zarb (2014). *Degree Monotone Paths*. DOI: [10.48550/arXiv.1405.1812](https://doi.org/10.48550/arXiv.1405.1812). URL: <https://arxiv.org/abs/1405.1812v1>.

*Commentary.*

For each k at least three and each n at or above (k−1)(k+2)/2, the greatest edge count over connected graphs with path order less than k is proposed to equal the greatest benchmark count. Their notation is f for the graph extremum and g for the benchmark. Proposition 3.4 sums the products of part sizes over unordered pairs of distinct parts, using the same recursion as StarDecompositions.Finite.edgeCount.

**Definition 1.8 (The two universal assertions).**

$$caroTuzaClaim \lor caroLauriZarbClaim$$

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The disjunction holds if at least one of the two universal equalities holds.

**Definition 1.9 (The eight parts).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.part`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.part` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Label the vertices from 0 to 48. Successive intervals of sizes 3, 4, 5, 6, 7, 7, 8 and 9 form the parts. The last three start at 25, 32 and 40 and are called A, B and C.

**Definition 1.10 (The deleted matching).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.deletedEdges`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.deletedEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With one-based subscripts inside each part, delete AᵢBᵢ for 1 ≤ i ≤ 3, Aᵢ₊₃Cᵢ for 1 ≤ i ≤ 4, and Bᵢ₊₃Cᵢ₊₄ for 1 ≤ i ≤ 5. Each vertex in A, B, or C appears once among the deleted endpoints.

**Definition 1.11 (The connected graph on 49 vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep the pairs in different parts other than the deleted matching. Each outside vertex has an edge to every first-part vertex, giving connectedness. The ambient degree of part j, with zero-based j, is 46−j. The degree sum 2048 gives 1024 edges. Every edge joins distinct degree classes, so a weakly monotone path visits at most eight vertices.

**Theorem 1.12 (Both universal equalities fail).**

$$\neg (caroTuzaClaim \lor caroLauriZarbClaim)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/caro-degree-monotone-extremal-equality` (refuted) by `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"caro-degree-monotone-extremal-equality","declaration_gid":"D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro and Zsolt Tuza (2026). *The Albertson–Turán problem and degree-monotone paths*. DOI: [10.48550/arXiv.2612.16388](https://doi.org/10.48550/arXiv.2612.16388). URL: <https://arxiv.org/abs/2612.16388v1>.

*Acknowledgement.* Yair Caro, Josef Lauri, and Christina Zarb (2014). *Degree Monotone Paths*. DOI: [10.48550/arXiv.1405.1812](https://doi.org/10.48550/arXiv.1405.1812). URL: <https://arxiv.org/abs/1405.1812v1>.

*Commentary.*

At order 49 the thresholds are 36 for r=8 and 44 for k=9. The exact list recursion enumerates 89 strictly increasing positive eight-tuples of sum 49. Its induction uses the fact that the least remaining part size cannot exceed the average of the remaining entries. The minimum square sum is 359, attained by (2, 3, 4, 6, 7, 8, 9, 10). Both benchmark formulas have greatest value 1021. The connected witness has 1024 edges and is admissible for both graph maxima.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.HasDegreeMonotonePathBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.ValidParts`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.caroLauriZarbClaim`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.caroTuzaClaim`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.deletedEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.distinctPartEdgeCounts`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.graphEdgeCounts`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.part`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/DegreeMonotone/CaroDegreeMonotoneExtremalRefutation.totalMinusWithin`
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker](../StarDecompositions/ScoreChecker.md)

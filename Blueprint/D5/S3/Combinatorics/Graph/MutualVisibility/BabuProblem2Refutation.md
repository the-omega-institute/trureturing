# A 42-vertex counterexample to Babu et al. Problem 2

## Abstract

The Cartesian product of the three-vertex path and the Heawood graph refutes the proposed domination lower bound.

**Theorem 1.1 (The proposed domination lower bound fails).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/babu-bresar-lakshmanan-samadi-2025-problem-2` (refuted) by `D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"babu-bresar-lakshmanan-samadi-2025-problem-2","declaration_gid":"D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Saneesh Babu, Boštjan Brešar, Aparna Lakshmanan S, Babak Samadi (2025). *Distance mutual-visibility coloring: relations with (total) domination, exact distance graphs and graph products*. DOI: [10.48550/arXiv.2510.10284](https://doi.org/10.48550/arXiv.2510.10284). URL: <https://arxiv.org/abs/2510.10284v1>.

*Commentary.*

Problem 2 in §8 asks whether every pair of connected graphs satisfies the lower bound obtained from Theorem 15 by replacing 2-packing numbers with ordinary domination numbers. A Cartesian product edge changes one coordinate along an edge of its factor.

Distinct equally colored vertices must either be adjacent or have a common neighbor of a different color. An edge is a geodesic. For a nonadjacent pair the two edges through such a neighbor give a geodesic of length two. Conversely, a witnessing geodesic has one or two edges, and its internal vertex in the latter case must lie outside the color class.

Use the path on vertices 0, 1, 2 and the incidence graph with points and lines indexed modulo seven. Point i is incident with line j when i minus j has residue 0, 1 or 3. Both factors are connected. The two path endpoints share a color and the middle vertex takes the other. The Heawood graph uses one color on each side. Each factor has a nonadjacent pair, so two colors are necessary. The path center dominates its path. Four closed neighborhoods are needed to cover the fourteen Heawood vertices, and lines 0 and 1 together with points 5 and 6 give such a cover.

Give each of the six layer and side pairs its own color. For the lower bound, label point i in layer t by i plus twice t modulo seven and line j in layer t by j plus four plus twice t modulo seven. Distinct equally labeled vertices have no one-edge or two-edge walk between them. Each color class therefore injects into the seven labels. The forty-two vertices require six colors, whereas the proposed lower bound is eight.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/DistanceTwoColoring](DistanceTwoColoring.md)
- Dependency: [D5/S3/ConceptDynamics/GraphColoring/GraphCoverDomination](../../../ConceptDynamics/GraphColoring/GraphCoverDomination.md)

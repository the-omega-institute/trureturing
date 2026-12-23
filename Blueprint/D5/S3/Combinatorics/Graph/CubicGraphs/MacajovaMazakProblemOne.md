# Máčajová–Mazák Problem 1 at cyclic connectivity exactly three

## Abstract

Máčajová–Mazák Problem 1 at cyclic connectivity exactly three

The published Problem 1 asks whether each rational r in (0,1) occurs for each specified k ≥ 2. This dossier settles the registered k = 3 subcase between the Petersen value 4/5 and the reported threshold 23/27. Agarský's Theorem 4 reports (23/27,1), with 23/27 discussed at full replacement. The one-part restriction uses the quasi-bipartite count of Karabáš et al. Priority beyond the bounded preregistration literature screen remains unverified.

**Definition 1.1 (Exact maximum three-perfect-matching coverage).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.HasMaximumCoverage`

*Formalization.* `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.HasMaximumCoverage` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

For a finite SimpleGraph, divide the cardinality of the union of the three native perfect matching edge sets by the cardinality of the whole graph edge set. All triples have fraction at most r, and there exists a triple of perfect matchings with fraction exactly r.

**Definition 1.2 (Exact cyclic edge connectivity three).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.HasCyclicEdgeConnectivityThree`

*Formalization.* `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.HasCyclicEdgeConnectivityThree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

For every vertex set Q for which both induced graphs on Q and its complement contain cycles, the number of undirected graph edges crossing the partition is at least three. There exists such a Q with exactly three crossing edges.

**Theorem 1.3 (All rational ratios in the registered gap).**

Lean statement: `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.registered_45924`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.registered_45924` (`✓ std3`). ∎

*Resolves.* `Problems/macajova-mazak-2026-problem-1-cyclic-three-gap` (proved) by `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.registered_45924`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"macajova-mazak-2026-problem-1-cyclic-three-gap","declaration_gid":"D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.registered_45924","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Edita Máčajová and Ján Mazák (2026). *On covering cubic graphs with three perfect matchings*. DOI: [10.7151/dmgt.2622](https://doi.org/10.7151/dmgt.2622). URL: <https://arxiv.org/abs/2509.05501v2>.

*Commentary.*

For every rational r with 4/5 < r < 23/27 and every natural N, there exist a type V with a Fintype instance and a SimpleGraph G on V. G is regular of degree three, its order exceeds N, the maximum three-perfect-matching coverage fraction is r, and its cyclic edge connectivity is exactly three. The construction uses an even prism with t vertices per part, replacing a vertices in one part by vertex-deleted Petersen graphs. A split fiber forces at least two internal crossing edges by restoring the missing root on the majority-port side. Two or more split fibers force at least four. If exactly one fiber splits and the total cut has size at most two, all remaining vertices lie on one side by connectivity of the base minus that vertex. All three ports are then on that side, contrary to the Petersen cut bound. Without split fibers, a nontrivial base cut supplies three crossing edges. The selected block contains an inner pentagon, and every vertex of its complement has at least two neighbors in the complement, so the complement contains a cycle. The block boundary has three edges. For r = p/q, choose even s at least four with s > N, put t = s(4p − 3q) and a = s(q − p). Then 1 ≤ a ≤ t, t is even and at least four, t + 3a = sp, t + 4a = sq, and order 2t + 8a = 2sq exceeds N.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.HasCyclicEdgeConnectivityThree`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.HasMaximumCoverage`
- Truth anchor: `D5/S3/Combinatorics/Graph/CubicGraphs/MacajovaMazakProblemOne.registered_45924`
- Dependency: [D5/S3/Combinatorics/Graph/CubicGraphs/EvenPrism](EvenPrism.md)

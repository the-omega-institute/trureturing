# Dubinsky–Chao–Massri–Taubin Conjecture 17 and Dubinsky–Massri–Taubin Conjecture 22

## Abstract

The sharp spanning-tree cycle intersection bound and comparison at fixed order and size.

**Definition 1.1 (Spanning trees).**

$$T \in SpanningTree\left(G\right) \Leftrightarrow \left(T \le G \land IsTree\left(T\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.SpanningTree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

The ambient graph and each tree are simple graphs on the same finite vertex type.

**Definition 1.2 (Chords).**

$$chords\left(G, T\right) = E\left(G\right)\setminus E\left(T\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.chords` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

All edges are unordered pairs of vertices.

**Definition 1.3 (Fundamental cycles).**

$$fundamentalCycle\left(T, c\right) = \left\{c\right\}\cup PathEdges\left(T, c\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.fundamentalCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

The unique tree path joins the endpoints of the chord. Inserting the chord gives the fundamental cycle. Its only edge outside the tree is the chord itself.

**Definition 1.4 (Terminal edges).**

$$terminalPair\left(T, c\right) = \left\{first\left(P\right), last\left(P\right)\right\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.terminalPair` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

P is the unique tree path for the chord c. Reversing P interchanges the two terminal edges. Chords have paths of length at least two.

**Definition 1.5 (Intersecting pairs).**

$$A \in intersectingPairs\left(G, T\right) \Leftrightarrow \left(TwoChordSubset\left(A, G, T\right) \land ShareTreeEdge\left(A, T\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.intersectingPairs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

A ranges over two-element subsets of the chords. A pair qualifies if a single tree edge belongs to both fundamental cycles. Distinct cycles cannot share a chord.

**Definition 1.6 (The spanning-tree intersection score).**

$$score\left(G, T\right) = card\left(intersectingPairs\left(G, T\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.score` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

Each qualifying unordered pair contributes one.

**Definition 1.7 (The sharp lower bound).**

$$L\left(N, \nu\right) = N \cdot choose\left(q, 2\right) + q \cdot r$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.lowerBound` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

N is the number of tree edges and ν is the number of chords. For positive N, q and r are the quotient and remainder of 2ν by N. The one-vertex computation uses its empty chord set directly.

**Definition 1.8 (Regularity at fixed cyclomatic number).**

$$NuRegular\left(G\right) \Leftrightarrow \left(\exists u \in V,\; Universal\left(G, u\right) \land \left(\forall x \in V,\; x \ne u \Rightarrow \left(degree\left(G, x\right) = q + 1 \lor degree\left(G, x\right) = q + 2\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.NuRegular` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

These are degrees in G. In the induced graph with the center removed they are q and q+1. The degree requirement is vacuous at order one.

**Definition 1.9 (The graph's minimum intersection score).**

$$mstci\left(G\right) = min\left(TreeScores\left(G\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.mstci` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

TreeScores is the set of scores of all spanning trees of G. A connected graph has a spanning tree, so its minimum is attained. The totalized definition returns zero when this set is empty.

**Theorem 1.10 (Comparison at equal order and size).**

$$\forall V \in FiniteType,\; \forall W \in FiniteType,\; \forall G \in SimpleGraph\left(V\right),\; \forall H \in SimpleGraph\left(W\right),\; NuRegular\left(G\right) \Rightarrow \left(Connected\left(H\right) \Rightarrow \left(card\left(V\right) = card\left(W\right) \Rightarrow \left(card\left(E\left(G\right)\right) = card\left(E\left(H\right)\right) \Rightarrow mstci\left(G\right) \le mstci\left(H\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.result` (`✓ std3`). ∎

*Resolves.* `Problems/dubinsky-chao-massri-taubin-spanning-cycle-intersection` (proved) by `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dubinsky-chao-massri-taubin-spanning-cycle-intersection","declaration_gid":"D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Manuel Dubinsky, Kun-Mao Chao, César Massri and Gabriel Taubin (2024). *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*. DOI: [10.48550/arXiv.2404.17428](https://doi.org/10.48550/arXiv.2404.17428). URL: <https://arxiv.org/abs/2404.17428v1>.

*Acknowledgement.* Manuel Dubinsky, César Massri and Gabriel Taubin (2024). *Three aspects of the MSTCI problem*. DOI: [10.48550/arXiv.2301.07643](https://doi.org/10.48550/arXiv.2301.07643). URL: <https://arxiv.org/abs/2301.07643v2>.

*Commentary.*

V and W are arbitrary finite vertex types. The two papers call the cyclomatic number ν and μ respectively. Both source labels refer to the same comparison.

Deleting a first terminal edge separates its outer endpoint from the remaining path. A shared second terminal edge determines which side contains the rest of both paths. Reversing the paths gives the same argument for the last edge. Thus the unordered terminal pair determines both endpoints of the chord.

Count the chords incident to each tree edge as a terminal edge. Each chord contributes twice. Pairs counted in a fiber of this incidence relation intersect, and injectivity makes the unordered pairs from different fibers disjoint. Summing the binomial counts gives a lower bound on every spanning-tree score.

The integer product of two consecutive differences from q is nonnegative. It gives an affine lower bound for each binomial count with equality at q and q+1. Summing uses the quotient and remainder of twice the chord count. The number of tree edges is one less than the order, so the bound depends only on order and size.

In the star all chord paths have two edges. Every intersecting pair is counted in a terminal fiber, and each fiber size is the degree of its leaf minus one. The regularity condition makes each size q or q+1, giving equality. With zero chords every score is zero. At order one both graphs are edgeless trees and have minimum score zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.NuRegular`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.SpanningTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.chords`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.fundamentalCycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.intersectingPairs`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.lowerBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.mstci`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.score`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpanningCycleIntersection/DubinskyChaoMassriTaubin.terminalPair`

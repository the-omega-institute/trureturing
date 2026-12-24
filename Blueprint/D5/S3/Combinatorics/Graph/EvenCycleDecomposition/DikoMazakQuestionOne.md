# Diko–Mazák Question 1

## Abstract

Both degree six and degree eight admit simple two-vertex-connected graphs with even edge counts and no even cycle decomposition.

Diko and Mazák ask whether a simple two-vertex-connected graph of degree six or eight can have an even number of edges and admit no even cycle decomposition. [arXiv v1, §4, Question 1](https://arxiv.org/html/2611.41240v1#Thmconjecture1)

**Theorem 1.1 (A witness at each degree).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOne.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOne.result` (`✓ std3`). ∎

*Resolves.* `Problems/diko-mazak-2026-question-1` (proved) by `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOne.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"diko-mazak-2026-question-1","declaration_gid":"D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOne.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

For each prescribed degree, the theorem gives a simple graph with decidable adjacency represented by a set of strictly increasing endpoint pairs. Every vertex has the prescribed degree and the graph has an even number of edges. It has at least three vertices and the induced graph on the remaining vertices is connected after deleting any single vertex.

An ordinary even cycle decomposition assigns each graph edge to exactly one simple cycle of even length. Reading the vertices of each closed cycle walk in order gives a cyclic word whose normalized edge set represents the same cycle. Giving each cycle its own color preserves the edge partition and satisfies the condition that distinct cycles of the same color have disjoint vertex sets.

Each cycle projects to the edges of the complete graph on five centers whose terminal links it uses. The even block cuts and the two cycle edges available at each center force projected degrees zero or two. The internal gadget contributions have even total parity because every used terminal link pairs two gadgets with the same internal edge parity. Center edges also contribute an even total. Each nonempty projection therefore has four edges, and these projections would have to partition the ten edges on the five centers.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOne.result`
- Dependency: [D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore](DikoMazakQuestionOneCore.md)

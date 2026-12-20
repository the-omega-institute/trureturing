# A graph with no semi-transitively orientable edge contraction

## Abstract

A 27-vertex categorical product of triangles refutes safe edge contraction.

**Definition 1.1 (Question 6.1 on safe edge contraction).**

Lean statement: `D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.claim` (`✓ std3`).

*Citation.* Ilkyoo Choi, Jinha Kim and Minki Kim (2019). *On operations preserving semi-transitive orientability of graphs*. DOI: [10.1007/s10878-018-0358-7](https://doi.org/10.1007/s10878-018-0358-7). URL: <https://arxiv.org/abs/1810.11620v1>.

*Commentary.*

Question 6.1 in §6 on page 14 of arXiv:1810.11620v1 asks whether a non-empty semi-transitively orientable graph has an edge whose contraction is semi-transitively orientable. The claim quantifies over finite simple graphs with at least one edge. It allows any fresh orientation of the contracted graph. Simple contraction merges adjacent endpoints, removes loops, and coalesces duplicate edges.

An orientation chooses exactly one direction per edge. It is semi-transitive when it is acyclic and each directed path on at least four distinct vertices with a forward arc from its first to its last vertex has every forward arc between its vertices. In an acyclic orientation, any edge between vertices on such a path must point forward, so this is the source's absence of non-transitive induced shortcuts. The source imposes no in-degree bound. The exact wording and numbering are verified for arXiv v1. The full journal text requires subscription access.

**Theorem 1.2 (Every edge contraction of the categorical cube fails).**

Lean statement: `D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/choi-kim-kim-2018-safe-edge-contraction` (refuted) by `D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"choi-kim-kim-2018-safe-edge-contraction","declaration_gid":"D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ilkyoo Choi, Jinha Kim and Minki Kim (2019). *On operations preserving semi-transitive orientability of graphs*. DOI: [10.1007/s10878-018-0358-7](https://doi.org/10.1007/s10878-018-0358-7). URL: <https://arxiv.org/abs/1810.11620v1>.

*Commentary.*

Take the categorical product of three triangles, with 27 vertices in {0,1,2}³ and adjacency when all three coordinates differ. Orient each edge by increasing first coordinate. This is acyclic, and every directed path has at most three vertices. In each coordinate an independent permutation sends 0 and 1 to the corresponding distinct endpoint coordinates of any ordered edge and preserves adjacency.

After contracting 000 and 111, the merged vertex is adjacent to each of 200, 022, 211, 002 and 121. Those vertices induce a chordless cycle in the listed order, so the six vertices induce the wheel W₅. The coordinate permutations transport this induced wheel to every ordered edge contraction.

The proof encodes the ten wheel edges by ten bits and checks all 1,024 orientations by kernel reduction. Each contains a directed triangle, a directed five-cycle on the rim, or a directed path on four distinct vertices with a forward closing arc and a missing diagonal. Pulling back any proposed semi-transitive orientation along the induced wheel inclusion preserves acyclicity and path completion. The wheel obstruction gives a contradiction for every edge.

Theorems 1.1 and 1.2 of the source give the neighborhood comparability condition and the wheel obstruction, and Proposition 1.5 gives heredity under vertex deletion. These published results also explain the obstruction. No answer to Question 6.1 was located in the preregistered literature search. The full journal wording and absolute publication priority remain unverified.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/ErdosGyarfasBridgeContraction](../ErdosGyarfasBridgeContraction.md)
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/Orientations](../StarDecompositions/Orientations.md)
- Dependency: [D5/S3/Combinatorics/Graph/Walks/GallaiRoy](../Walks/GallaiRoy.md)

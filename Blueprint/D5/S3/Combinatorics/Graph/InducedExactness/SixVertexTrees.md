# A common exact host of order fifteen

## Abstract

Three five-cliques give a common exact host for three six-vertex trees.

**Definition 1.1 (The three trees).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The broom has edges 01, 02, 03, 04 and 45. The double star has edges 01, 02, 03, 14 and 15. The spider has edges 01, 12, 23, 04 and 05, so its three legs have lengths three, one and one.

**Definition 1.2 (The host graph).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.host`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.host` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The host is the disjoint union of three cliques of order five.

**Theorem 1.3 (Exactness at order fifteen).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.exact_host`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.exact_host` (`✓ std3`). ∎

*Citation.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

For each listed tree, every induced six-vertex graph of the fifteen-vertex host is incomparable with the tree under spanning containment up to relabeling. Its five edges connect the pattern, so a copy would have to lie in a single five-vertex clique. For the reverse containment, each tree has four independent vertices. Their preimages would have to occupy four different host cliques, but there are only three. This is the lower-bound construction of Caro, Tuza and Zarb, Theorem 5.1(2).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.exact_host`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees.host`
- Dependency: [D5/S3/Combinatorics/Graph/InducedExactness/CaroTuzaZarbRamseyRefutation](CaroTuzaZarbRamseyRefutation.md)

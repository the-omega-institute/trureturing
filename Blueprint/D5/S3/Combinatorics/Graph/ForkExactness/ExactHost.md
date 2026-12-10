# Exact hosts for the five-vertex fork

## Abstract

Exact hosts for the five-vertex fork.

**Definition 1.1 (The fork).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.fork`

*Formalization.* `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.fork` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The graph on vertices 0 through 4 has edges 01, 02, 03 and 34.

**Definition 1.2 (Spanning containment).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.Spans`

*Formalization.* `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.Spans` (`✓ std3`).

*Citation.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

Spanning containment allows an arbitrary permutation of the vertices of the containing graph.

**Definition 1.3 (Exactness on five vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.ExactFive`

*Formalization.* `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.ExactFive` (`✓ std3`).

*Citation.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

The induced graph is isomorphic to the fork or incomparable with it under spanning containment in both directions.

**Definition 1.4 (Exact hosts).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.Exact`

*Formalization.* `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.Exact` (`✓ std3`).

*Citation.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

For every embedding of the five labeled vertices into the host, its pullback graph avoids strict graph inclusion with the fork in both directions.

**Theorem 1.5 (Induced restrictions).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.comap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.comap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composing vertex embeddings shows that exactness is inherited by induced subgraphs.

**Theorem 1.6 (Equivalence of the exactness conditions).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.exact_iff_exactFive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.exact_iff_exactFive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A spanning containment test can be made on a relabeled embedding. If that containment cannot be strict, the graphs are isomorphic. An isomorphism forces equal edge counts and therefore rules out either strict inclusion.

**Definition 1.7 (Two four-cliques).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.twoCliques`

*Formalization.* `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.twoCliques` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The host has a Boolean block label and four vertices per block, with edges between distinct vertices of the same block.

**Theorem 1.8 (An exact host of order eight).**

Lean statement: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.exact_twoCliques`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.exact_twoCliques` (`✓ std3`). ∎

*Citation.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

This is the two-clique construction from Theorem 5.1(2) of Caro, Tuza and Zarb. Any copy of the fork would force all five vertices into one block. Conversely, among five vertices in two blocks some block contains three vertices, which form a triangle. The fork has no triangle, so spanning containment fails in both directions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.Exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.ExactFive`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.Spans`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.comap`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.exact_iff_exactFive`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.exact_twoCliques`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.fork`
- Truth anchor: `D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.twoCliques`

# The exact host threshold for the six-vertex spider

## Abstract

The six-vertex spider with legs of lengths 2, 2 and 1 has exact host threshold eleven.

**Definition 1.1 (The six-vertex spider).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.T`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.T` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The graph on vertices 0 through 5 has edges 01, 12, 03, 34 and 05.

**Definition 1.2 (Exact hosts).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.Exact`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.Exact` (`✓ std3`).

*Citation.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

For every embedding of the six labeled vertices into the host, the pullback avoids strict graph inclusion with the spider in both directions. Testing every labeling makes this equivalent to requiring each induced six-vertex graph to be isomorphic to the spider or incomparable with it under spanning containment. The Lean condition is vacuous below order six. Such orders are below the attained maximum.

**Definition 1.3 (A twelve-vertex exact host).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The claim asserts that some simple graph on Fin 12 is exact for the spider.

**Theorem 1.4 (Exclusion at order twelve).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite enumeration yields 22 connected exact representatives on six vertices. Each has an induced four-vertex graph that fits as a spanning subgraph of the path P4. The check tests 1,524 attachments at order eight and yields zero connected exact representatives.

Exactness passes to induced subgraphs. A component with at least eight vertices supplies a connected induced eight-vertex graph by growing a connected set one vertex at a time. A component of size six or seven supplies a connected induced six-vertex graph and thus four vertices whose induced graph fits within P4. Together with any two vertices outside the component, they give a strict spanning subgraph of the spider. The path fits on vertices 2, 1, 0 and 5, and the two outside vertices fit on 3 and 4.

If all components have at most five vertices, select six vertices with at most two per component. If taking up to two vertices from each component yielded at most five, the host could have at most eleven vertices in total, attained by two components of size five and a singleton. The selected graph is a matching with isolates. It fits strictly within the spider using the perfect matching 05, 12 and 34. These cases rule out an exact host on twelve vertices.

**Theorem 1.5 (Exact value eleven).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.exact_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.exact_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

Two disjoint cliques of size five and one isolated vertex give an exact host of order eleven. Each induced six-vertex graph is disconnected and contains a triangle, so neither spanning containment direction holds. Every host of order at least twelve has an induced restriction on twelve vertices, which would inherit exactness. This settles the case of the spider with legs of lengths 2, 2 and 1 in Question 1 of Caro, Tuza and Zarb. For each tree, the question asks for its exact threshold or a proof of the stated interval.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.Exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.T`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.exact_threshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/Threshold.result`
- Dependency: [D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions](ConnectedObstructions.md)

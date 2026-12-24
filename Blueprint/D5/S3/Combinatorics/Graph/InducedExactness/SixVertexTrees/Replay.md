# Connected vertex attachments

## Abstract

Checked vertex attachments cover connected exact hosts of the three six-vertex trees.

**Definition 1.1 (Exactness in every labeling).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.RestrictedExact`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.RestrictedExact` (`✓ std3`).

*Citation.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

For every embedding of the six labeled vertices into a host, the induced pullback avoids strict graph inclusion with the pattern in both directions. This test is vacuous below order six. The paper’s Exact predicate also requires at least six vertices.

**Definition 1.2 (Representative covers).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.RepCover`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.RepCover` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every connected graph of the specified order satisfying RestrictedExact is isomorphic to a graph decoded from a listed mask. The defining implication runs from graph eligibility to representation in the list.

**Definition 1.3 (Checking one attachment block).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.checkAttachment`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.checkAttachment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At order n a block contains one row for each nonempty neighbor mask on the n minus one old vertices, in increasing mask order. Each row corresponds to appending the new vertex with those neighbors. A retained row gives a relabeling to a new representative. A rejected row labels six distinct vertices and certifies a strict comparison in one direction.

**Theorem 1.4 (The one-vertex cover).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.rep_cover_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.rep_cover_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every pattern, the list containing only the zero adjacency mask covers all connected graphs of order one satisfying RestrictedExact.

**Theorem 1.5 (Extending a cover by attachments).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.rep_cover_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.rep_cover_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let n be positive and let the parent list cover the restricted-exact connected graphs of order n. Each parent mask must be less than 2 to the power n(n − 1)/2. The blocks are paired with the parent masks in order, with one successful check per parent against the same target list. A connected induced prefix gives a parent representative. The checked attachment covers the last vertex, and restricted exactness rules out a rejecting row. Thus the target list covers order n plus one.

**Theorem 1.6 (Transferring an independent triple).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.independentTriple_of_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.independentTriple_of_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose a list covers the connected graphs of order n satisfying RestrictedExact for the pattern, and the independent-triple check succeeds on every listed mask. Every such graph has three distinct pairwise nonadjacent vertices, obtained by taking preimages under the representative isomorphism.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.RepCover`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.RestrictedExact`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.checkAttachment`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.independentTriple_of_cover`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.rep_cover_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay.rep_cover_step`
- Dependency: [D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees](../SixVertexTrees.md)
- Dependency: [D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced](../../SpiderExactness/ConnectedInduced.md)

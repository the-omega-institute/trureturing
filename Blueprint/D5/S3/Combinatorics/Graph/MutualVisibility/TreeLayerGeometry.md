# Geometry of tree visibility layers

## Abstract

A slide in a tree preserves the branch hull and the token counts in the components outside it.

**Definition 1.1 (Fixed-cardinality layer).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.Layer`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.Layer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Julián A. Fresán-Figueroa, Ilán A. Goldfeder, Aldo Lozano-Piña (2026). *Reconfiguration graphs of mutual-visibility sets*. DOI: [10.48550/arXiv.2610.24324](https://doi.org/10.48550/arXiv.2610.24324). URL: <https://arxiv.org/html/2610.24324v1>.

*Commentary.*

Induce the original mutual-visibility reconfiguration graph on visible configurations of cardinality k. The layer includes every feasible configuration of that cardinality.

**Theorem 1.2 (Adjacency in a layer).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.layer_adj_iff_slide`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.layer_adj_iff_slide` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Julián A. Fresán-Figueroa, Ilán A. Goldfeder, Aldo Lozano-Piña (2026). *Reconfiguration graphs of mutual-visibility sets*. DOI: [10.48550/arXiv.2610.24324](https://doi.org/10.48550/arXiv.2610.24324). URL: <https://arxiv.org/html/2610.24324v1>.

*Commentary.*

An edge replaces one token by a previously unoccupied neighbor in the host. Both configurations consist of the same intersection with one endpoint of the edge added. Equal cardinalities rule out the single-vertex addition or removal in MixedMove.

**Theorem 1.3 (The branch signature is invariant).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.layer_component_branch_signature`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.layer_component_branch_signature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Julián A. Fresán-Figueroa, Ilán A. Goldfeder, Aldo Lozano-Piña (2026). *Reconfiguration graphs of mutual-visibility sets*. DOI: [10.48550/arXiv.2610.24324](https://doi.org/10.48550/arXiv.2610.24324). URL: <https://arxiv.org/html/2610.24324v1>.

*Commentary.*

In a tree, a branch vertex has tokens in at least three components of its vertex deletion. The branch hull is the union of paths between branch vertices. Configurations in the same layer component have the same branch vertices, the same branch hull and the same token count in every component outside the hull. To prove this, compare occupied branches along each slide and use that visible tokens lie outside the branch hull.

When at least three visible tokens are present, the branch hull is nonempty and every component outside it contains at most one token. Every component outside a nonempty connected induced subtree has a unique edge back to it.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.Layer`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.layer_adj_iff_slide`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry.layer_component_branch_signature`
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/Model](Model.md)

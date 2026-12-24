# Core choices for tree visibility layers

## Abstract

Connected induced cores with qualifying local neighbor choices index the components of every tree visibility layer with at least three tokens.

**Definition 1.1 (Qualifying neighbor choices).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices.CoreChoice`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices.CoreChoice` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Julián A. Fresán-Figueroa, Ilán A. Goldfeder, Aldo Lozano-Piña (2026). *Reconfiguration graphs of mutual-visibility sets*. DOI: [10.48550/arXiv.2610.24324](https://doi.org/10.48550/arXiv.2610.24324). URL: <https://arxiv.org/html/2610.24324v1>.

*Commentary.*

A core is a nonempty connected induced subtree. At a core vertex of induced degree d, choose a subset of its outside neighbors. The minimum subset size is 3 − d for d at most one and zero otherwise. The union of the choices must have cardinality k.

**Definition 1.2 (Equivalence with layer components).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices.coreChoiceEquivLayerComponents`

*Formalization.* `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices.coreChoiceEquivLayerComponents` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Julián A. Fresán-Figueroa, Ilán A. Goldfeder, Aldo Lozano-Piña (2026). *Reconfiguration graphs of mutual-visibility sets*. DOI: [10.48550/arXiv.2610.24324](https://doi.org/10.48550/arXiv.2610.24324). URL: <https://arxiv.org/html/2610.24324v1>.

*Commentary.*

For k at least three, the equivalence sends a core and its choices to the component of the configuration consisting of the selected outside neighbors. The local lower bounds make the chosen core the hull of the branching vertices of the configuration's Steiner subtree. Each outside region has a unique attachment edge, so choices at distinct vertices are disjoint.

Conversely, within its occupied region a token can slide toward the branch hull until it reaches the outside endpoint of the attachment edge. These slides preserve visibility. Iterating gives a representative with every token at such an endpoint. The branch hull and occupied regions are invariant along slides, so the representative recovers the core and the chosen neighbors uniquely.

Theorem 5.5 of the cited paper describes the component of a supplied configuration as the Cartesian product of its occupied pendant subtrees. The core choices give an index for the entire set of components.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices.CoreChoice`
- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices.coreChoiceEquivLayerComponents`
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerGeometry](TreeLayerGeometry.md)

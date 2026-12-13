# Counting tree visibility layer components

## Abstract

A binomial generating polynomial gives the number of connected components in every fixed-cardinality mutual-visibility layer of a finite tree.

**Theorem 1.1 (The component-count coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.layer_component_count_eq_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.layer_component_count_eq_coeff` (`✓ std3`). ∎

*Resolves.* `Problems/fresan-figueroa-goldfeder-lozano-2026-tree-layer-component-count` (proved) by `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.layer_component_count_eq_coeff`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"fresan-figueroa-goldfeder-lozano-2026-tree-layer-component-count","declaration_gid":"D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.layer_component_count_eq_coeff","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Julián A. Fresán-Figueroa, Ilán A. Goldfeder, Aldo Lozano-Piña (2026). *Reconfiguration graphs of mutual-visibility sets*. DOI: [10.48550/arXiv.2610.24324](https://doi.org/10.48550/arXiv.2610.24324). URL: <https://arxiv.org/html/2610.24324v1>.

*Commentary.*

For every finite nonempty simple tree H and every natural k, the number of actual connected components of Layer H k equals the coefficient of degree k in smallLayerPolynomial plus corePolynomial H. The layer uses the original mutual-visibility model and host-edge token slides. The count includes isolated configurations and is zero for an empty layer.

For each nonempty connected induced core K, let m be the number of outside neighbors of a core vertex and d its degree in K. Sum the monomials with degree j and coefficient choose(m, j) from j = 3 − d when d is at most one, or j = 0 otherwise, through j = m. A factor with no eligible j is zero. Multiply these factors over the vertices of K and sum over K.

The local factors enumerate subsets of outside neighbors by size. Their choices are independent because an outside region has a unique attachment edge. The equivalence with actual components identifies the coefficient at k at least three with the number of components. The small-layer polynomial is 1 + X with an additional X² when the tree has at least two vertices. The core polynomial contributes zero at degrees zero, one and two.

Section 7 of the cited paper asks for a closed formula for this count. Section 2 gives the visibility and move definitions. Theorem 5.5 gives the product decomposition for the component of a supplied configuration. The formula counts the components by enumerating their cores and qualifying attachments.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCount.layer_component_count_eq_coeff`
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/TreeLayerCoreChoices](TreeLayerCoreChoices.md)

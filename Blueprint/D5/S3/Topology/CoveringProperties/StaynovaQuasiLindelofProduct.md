# Quasi-Lindelöfness of the unit-interval product

## Abstract

The product of the unit interval with any Hausdorff quasi-Lindelöf space is quasi-Lindelöf.

**Definition 1.1 (The quasi-Lindelöf covering property).**

Lean statement: `D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.IsQuasiLindelof`

*Formalization.* `D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.IsQuasiLindelof` (`✓ std3`).

*Citation.* Petra Staynova (2012). *A Note on Quasi-Lindelöf Spaces*. DOI: [10.48550/arXiv.1212.2869](https://doi.org/10.48550/arXiv.1212.2869). URL: <https://arxiv.org/abs/1212.2869v1>.

*Commentary.*

For every closed subset F and every cover of F by ambient open sets, a countable subfamily has union whose ambient closure contains F.

**Theorem 1.2 (The interval product is quasi-Lindelöf).**

Lean statement: `D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.staynova_unitInterval_prod`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.staynova_unitInterval_prod` (`✓ std3`). ∎

*Resolves.* `Problems/staynova-2012-unit-interval-quasi-lindelof-product` (proved) by `D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.staynova_unitInterval_prod`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"staynova-2012-unit-interval-quasi-lindelof-product","declaration_gid":"D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.staynova_unitInterval_prod","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Petra Staynova (2012). *A Note on Quasi-Lindelöf Spaces*. DOI: [10.48550/arXiv.1212.2869](https://doi.org/10.48550/arXiv.1212.2869). URL: <https://arxiv.org/abs/1212.2869v1>.

*Commentary.*

For every Hausdorff quasi-Lindelöf space X, the product of the real closed unit interval and X in that order, with the product topology, is quasi-Lindelöf. This answers the second question after Proposition 1.12.

In a compact regular second-countable space, the closures of a countable base form a compact network. Each point of an open neighborhood lies in a base element whose closure is contained in that neighborhood. This applies to the unit interval.

With the compact-network space in the second coordinate, restrict a closed set to each compact slice and project onto X. Each projection is closed. The horizontal sections of the original open cover at heights in the slice cover that projection. Apply quasi-Lindelöfness in X and choose one representative height and original cover member for each selected section.

The original cover members selected over all slices are countable. For a product neighborhood of a point of the closed set, choose a compact network member containing its height and contained in the vertical neighborhood. The corresponding horizontal closure condition gives a selected section meeting the horizontal neighborhood. Its representative height places the intersection point in the product neighborhood and in the selected union. The coordinate-swap homeomorphism gives the source order.

## References

- Truth anchor: `D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.IsQuasiLindelof`
- Truth anchor: `D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct.staynova_unitInterval_prod`

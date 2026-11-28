# Two categorical colours through simplex attachments

## Abstract

Two categorical colours through simplex attachments

**Theorem 1.1 (Extend the colouring of the root simplex).**

Lean statement: `D5/S3/Topology/StableCategory/RootedColourCover.categorical_colours_of_rooted_attachments`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RootedColourCover.categorical_colours_of_rooted_attachments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

The colouring extends across a relative vertex fold by assigning each new vertex the colour of its image. In a cone with one exceptional edge, an endpoint outside the attaching simplex can make the edge bichromatic. Each monochromatic region then contracts through the ambient cone into its retained trace, or contracts independently when that trace is empty.

**Theorem 1.2 (One ordinary subdivision gives a lower two-cover).**

Lean statement: `D5/S3/Topology/StableCategory/RootedColourCover.has_categorical_cover_of_rooted_attachments`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RootedColourCover.has_categorical_cover_of_rooted_attachments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Faces meeting a given colour contract by first restricting to that colour. A chain belongs to the lower region of any colour meeting its least face. Lifting the contractions to chains gives the categorical lower cover. The PL dual-block argument supplies the attachment hypotheses separately.

**Theorem 1.3 (Extend a colouring across a two-facet interface).**

Lean statement: `D5/S3/Topology/StableCategory/RootedColourCover.two_cones_extend_colours`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RootedColourCover.two_cones_extend_colours` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Two cones meet along the two facets of one ridge. Split the two extra vertices when a prescribed colour is free. If those vertices are pinned to the same colour, give a free ridge vertex that colour and use the fact that their edge is absent from the second cone. The two traces admit the relative cone fences, with independent contractions for empty traces.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/RootedColourCover.categorical_colours_of_rooted_attachments`
- Truth anchor: `D5/S3/Topology/StableCategory/RootedColourCover.has_categorical_cover_of_rooted_attachments`
- Truth anchor: `D5/S3/Topology/StableCategory/RootedColourCover.two_cones_extend_colours`
- Dependency: [D5/S3/Geometry/FiniteAlexanderDualCollapse](../../Geometry/FiniteAlexanderDualCollapse.md)
- Dependency: [D5/S3/Topology/StableCategory/DetachedApexMixedCone](DetachedApexMixedCone.md)
- Dependency: [D5/S3/Topology/StableCategory/FacetClusterFold](FacetClusterFold.md)

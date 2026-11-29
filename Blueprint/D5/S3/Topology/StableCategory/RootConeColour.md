# Categorical colouring of a two-cone root

## Abstract

Categorical colouring of a two-cone root

**Theorem 1.1 (Two faces cover the shared vertices of the cones).**

Lean statement: `D5/S3/Topology/StableCategory/RootConeColour.two_cones_categorical_colours`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RootConeColour.two_cones_categorical_colours` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Give private vertices their cone's colour. Assign each common vertex to one of the two chosen faces containing it. A monochromatic face in the other cone has all its vertices in the chosen face, so it lies in its assigned cone as well. This gives a root colouring that can be extended across subsequent simplex attachments. The Library checks the three-facet and four-facet dual-path applications.

**Theorem 1.2 (Attach a branch along one colour's relative contraction).**

Lean statement: `D5/S3/Topology/StableCategory/RootConeColour.categorical_colours_union_of_relative_branch`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/RootConeColour.categorical_colours_union_of_relative_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

The chosen colour's fence fixes every shared point and lands in the old lower set. It extends by the identity there. The other colour has disjoint lower regions and joins their ambient contractions through comparability paths. This is the gluing step for the subdivision cover with independently coloured branches.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/RootConeColour.categorical_colours_union_of_relative_branch`
- Truth anchor: `D5/S3/Topology/StableCategory/RootConeColour.two_cones_categorical_colours`
- Dependency: [D5/S3/Topology/StableCategory/RootedColourCover](RootedColourCover.md)

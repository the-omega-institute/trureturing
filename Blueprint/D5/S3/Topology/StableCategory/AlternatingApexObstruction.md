# The obstruction from alternating exterior contacts

## Abstract

The obstruction from alternating exterior contacts

**Theorem 1.1 (Six alternating edges obstruct a relative two-cover of the cone's points).**

Lean statement: `D5/S3/Topology/StableCategory/AlternatingApexObstruction.six_edge_path_cone_has_no_relative_point_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/AlternatingApexObstruction.six_edge_path_cone_has_no_relative_point_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David Mosquera-Lois and Kohei Tanaka (2026). *Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces*. DOI: [10.48550/arXiv.2609.39615](https://doi.org/10.48550/arXiv.2609.39615). URL: <https://arxiv.org/abs/2609.39615v1>.

*Commentary.*

Colour six consecutive path edges alternately and include both endpoints of every assigned edge in its old region. In the cone, the colour receiving the apex can meet exterior paths over at most one of its old components. Its other interior path must lie in the opposite region and joins two distinct components there. An order retraction fixing the prescribed old points cannot join those components.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/AlternatingApexObstruction.six_edge_path_cone_has_no_relative_point_cover`
- Dependency: [D5/S3/Topology/StableCategory/RelativeCoverNecessity](RelativeCoverNecessity.md)
- Dependency: [D5/S3/Topology/SubdivisionCategoricalCover](../SubdivisionCategoricalCover.md)

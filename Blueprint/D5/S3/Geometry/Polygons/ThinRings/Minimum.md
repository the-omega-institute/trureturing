# The sharp minimum for every positive radius

## Abstract

The sharp minimum for every positive radius.

For the normalized real zonotope H_n, let R(n) be its lattice sites outside erosion by the closed radius-(n+1) square. Write N(n,p) for the number of sites of R(n) in the closed radius-n box at p, E(n) for the real extreme points of H_n, and Q(n)=2n²+2n+1. The center is included in its own count. This is the ring in Mehrdad’s question in §7.2.

**Theorem 1.1 (Every ring center meets the threshold).**

$$\forall n \in \mathbb{N},\; ((1 \leq n) \implies (\forall p \in (\mathbb{Z} \times \mathbb{Z}),\; ((p \in \operatorname{R}\left(n\right)) \implies (2n^{2}+2n+1 \leq \operatorname{N}\left(n, p\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Minimum.thin_ring_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Navid Mehrdad (2026). *Minimum cores in lattice graphs: zonotope structure and quartic growth*. URL: <https://arxiv.org/html/2611.18633v1#S7.SS2>.

*Commentary.*

At radii 1 through 6, the exact halfplanes and row checks transfer the finite count to H_n. At radii n≥7, symmetry moves each center to the lower-left sector while preserving its count. Integral representations give the hull count at each left endpoint, and the two-endpoint row argument gives the lower bound throughout the sector.

**Theorem 1.2 (An actual lattice vertex attains the threshold).**

$$\forall n \in \mathbb{N},\; ((1 \leq n) \implies ((\forall p \in (\mathbb{Z} \times \mathbb{Z}),\; ((p \in \operatorname{R}\left(n\right)) \implies (2n^{2}+2n+1 \leq \operatorname{N}\left(n, p\right)))) \land \exists p \in (\mathbb{Z} \times \mathbb{Z}),\; ((p \in \operatorname{R}\left(n\right)) \land ((\operatorname{embed}\left(p\right) \in \operatorname{E}\left(n\right)) \land (\operatorname{N}\left(n, p\right) = 2n^{2}+2n+1)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Polygons/ThinRings/Minimum.thin_ring_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Navid Mehrdad (2026). *Minimum cores in lattice graphs: zonotope structure and quartic growth*. URL: <https://arxiv.org/html/2611.18633v1#S7.SS2>.

*Commentary.*

The hull has a lattice extreme point. It belongs to R(n) and has closed count Q(n), so the ring is nonempty and its minimum equals Q(n).

## References

- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Minimum.thin_ring_lower`
- Truth anchor: `D5/S3/Geometry/Polygons/ThinRings/Minimum.thin_ring_minimum`
- Dependency: [D5/S3/Geometry/Polygons/MehrdadThinRing](../MehrdadThinRing.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/BoundaryWalk](BoundaryWalk.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/FacetProfiles](FacetProfiles.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints](LeftEndpoints.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/SectorSeparation](SectorSeparation.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/SmallRadii](SmallRadii.md)
- Dependency: [D5/S3/Geometry/Polygons/ThinRings/VertexCounts](VertexCounts.md)

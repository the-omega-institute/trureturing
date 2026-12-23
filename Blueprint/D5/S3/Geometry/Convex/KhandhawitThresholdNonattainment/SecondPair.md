# Area contradiction at the normalized second pair

## Abstract

The area equality at the second threshold pair is incompatible with the normalized containment conditions.

**Theorem 1.1 (Incompatible height and supporting contacts).**

Lean statement: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/SecondPair.integrated_height_hull_contradiction`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/SecondPair.integrated_height_hull_contradiction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tirasan Khandhawit (2026). *Minimum-Area Convex Hulls of Three Objects and Moser's Worm Problem*. DOI: [10.48550/arXiv.2612.00211](https://doi.org/10.48550/arXiv.2612.00211). URL: <https://arxiv.org/abs/2612.00211v1>.

*Commentary.*

Assume 15/32 < a < 1/2, 0 < θ < π/12, θ < φ < π/6, and tan φ > 1/2, with the balance and crossing equations. Put b = (1 − a)/2. Let K be compact and convex and contain (0, 0), (cos φ, −sin φ), a side-1/2 equilateral triangle with first edge directed at θ − φ in counterclockwise order, and an axis-aligned a by b rectangle. If a sin φ + b cos φ = cos(π/6 − θ)/2, then the area of K cannot equal (a sin φ + b cos φ)/2.

The two equalities would determine K from the segment endpoints and two triangle vertices and force rectangle contacts on its supporting lines. Those contacts require a rectangle height strictly greater than b.

## References

- Truth anchor: `D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/SecondPair.integrated_height_hull_contradiction`
- Dependency: [D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/AreaContact](AreaContact.md)
- Dependency: [D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/HeightHull](HeightHull.md)

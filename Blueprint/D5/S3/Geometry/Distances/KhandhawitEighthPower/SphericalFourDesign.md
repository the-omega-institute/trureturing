# Eighth-power distance rigidity and spherical four-designs

## Abstract

Khandhawit Conjecture 4.3 at p = 4 gives a count with multiplicity and a tight spherical four-design at equality.

**Theorem 1.1 (The off-center bound and the equality design).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/SphericalFourDesign.eighth_power_spherical_four_design`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/SphericalFourDesign.eighth_power_spherical_four_design` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tirasan Khandhawit (2026). *Constant distance potentials, cross-polytopes and tight spherical 5-designs*. DOI: [10.48550/arXiv.2612.17520](https://doi.org/10.48550/arXiv.2612.17520). URL: <https://arxiv.org/abs/2612.17520v1>.

*Commentary.*

In dimension d at least two, suppose the sum of eighth powers of distances to a finite indexed family is constant on a sphere of positive radius and at least one point differs from its center. At least d(d+3)/2 indices are off center, with repeated points counted by their indices.

If the total index count equals d(d+3)/2, the points have a common positive radius about the testing sphere's center. Each displacement is that radius times its unit direction. The directions are distinct and form a set with N elements. Their four unweighted zonal identities hold for every unit test direction, and their equal-weight average of every real coordinate polynomial of total degree at most four equals its normalized round integral on the unit sphere.

Polynomial harmonic extraction gives the weighted zonal equations from constancy. The paired kernel and strict radial correction give the bound and common radius at equality. The resulting unweighted zonal equations match the normalized round moments, which determine all polynomial averages through degree four.

## References

- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/SphericalFourDesign.eighth_power_spherical_four_design`
- Dependency: [D5/S3/Geometry/Distances/KhandhawitEighthPower/SphereRigidity](SphereRigidity.md)
- Dependency: [D5/S3/Geometry/Distances/KhandhawitEighthPower/ZonalDesign](ZonalDesign.md)
- Dependency: [D5/S3/Geometry/SphericalDesigns/RoundMoments](../../SphericalDesigns/RoundMoments.md)

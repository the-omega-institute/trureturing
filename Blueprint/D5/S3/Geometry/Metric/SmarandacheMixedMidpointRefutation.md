# A strict mixed midpoint locus in real three-space

## Abstract

No nonzero real polynomial of degree at most two vanishes on this strict mixed midpoint locus.

Smarandache's Open Problem 9.3 asks what happens when two ellipsoids or a sphere and an ellipsoid replace the two spheres in the ratio-division construction. The scope here is quadratic containment for one mixed pair at the origin and ratio k = 1. Smarandache, arXiv:1003.2153v4, PDF page 11. https://arxiv.org/pdf/1003.2153v4#page=11

**Definition 1.1 (Strict midpoint locus).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.InLocus`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.InLocus` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

The origin belongs to the unit sphere centered at (1,0,0) and to the ellipsoid 2x² + (y − 3/2)² + z² = 9/4. Choose one line through the origin and an endpoint on each surface. Both endpoints differ from the origin and from each other. Take their midpoint.

**Definition 1.2 (Real polynomial evaluation).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.evalQuadratic`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.evalQuadratic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

The coefficients multiply 1, x, y, z, x², y², z², xy, xz and yz, in that order.

**Definition 1.3 (Quadratic containment).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.claim`

*Formalization.* `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

Some real coefficient vector has at least one nonzero entry and evaluates to zero at every member of the strict locus.

**Theorem 1.4 (No containing quadric).**

Lean statement: `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Florentin Smarandache (2010). *Nine Solved and Nine Open Problems in Elementary Geometry*. DOI: [10.48550/arXiv.1003.2153](https://doi.org/10.48550/arXiv.1003.2153). URL: <https://arxiv.org/abs/1003.2153v4>.

*Commentary.*

For a direction (x,y,z), the respective second parameters on the line are 2x/(x² + y² + z²) and 3y/(2x² + y² + z²). Ten rational directions give nonzero and unequal parameters. Their midpoints give ten linear equations in the coefficients, whose only real solution is zero. The direction (1,−1,0) gives the origin itself as a midpoint of two distinct nonzero endpoints. https://github.com/the-omega-institute/trureturing/issues/46439

The z = 0 restriction is the mixed planar example in unsolved-science #623. The six-coefficient planar certificate in #3757 leaves the spatial monomials untested. The classification of arbitrary pairs and ratios in 9.3 remains open in this development. https://github.com/Okidoki9903/unsolved-science/pull/623 https://github.com/Okidoki9903/unsolved-science/pull/3757

## References

- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.InLocus`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.claim`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.evalQuadratic`
- Truth anchor: `D5/S3/Geometry/Metric/SmarandacheMixedMidpointRefutation.result`
- Dependency: [D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation](SmarandacheSphereInclusionRefutation.md)

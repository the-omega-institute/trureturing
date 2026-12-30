# Fixed integer queries for two projective cosine gates

## Abstract

A fixed finite integer cube identifies an unordered pair of real projective cosine gates.

**Theorem 1.1 (Recovery of a pair on the integer cube).**

Lean statement: `D5/S3/Geometry/AngularReadouts/FixedQueryCosinePairs.cube_recovers`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/FixedQueryCosinePairs.cube_recovers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In four real dimensions, use every nonzero integer query whose coordinate magnitudes are at most the integer radius. For every radius at least 31 this finite set determines an unordered pair of projective directions from the sum of their gate values at threshold one eighth. The same fixed set works for all real directions, including a pair with repetition.

Choose unit representatives with nonnegative mutual inner product. Rounding 28 times the unit vector in their sum direction and allowing three positions on either side in each coordinate gives a product grid of seven integers per coordinate. It lies in the cube of radius 31. Both gates are strictly active throughout that grid.

Multiplication by the squared query norm gives two unclipped quadratics on this grid. Any competing pair realizes one of three nonempty activity patterns at each point. The product of their three quadratic differences vanishes on the grid, so multivariate interpolation forces one difference to be identically zero. The coordinate trace counts the active terms, since each individual quadratic has trace one half. Thus the sum of the two rank-one quadratic forms agrees everywhere.

The summed forms determine a nonorthogonal unordered pair, including the repeated case. For an orthogonal pair a second grid centered on one representative isolates its single quadratic, and subtraction identifies the other direction. The prior three-direction obstruction applies to every fixed finite integer query set. The radius 31 is sufficient.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/FixedQueryCosinePairs.cube_recovers`
- Dependency: [D5/S3/Geometry/AngularReadouts/FixedQueryCosineCollision](FixedQueryCosineCollision.md)
- Dependency: [D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates](ProjectiveCosineGates.md)

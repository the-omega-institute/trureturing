# Linear images of rational simplex fibers

## Abstract

Rational simplex fibers have finite rational image hulls and rational image preimages.

**Theorem 1.1 (The finite rational image hull).**

Lean statement: `D5/S3/Geometry/Convex/RationalSimplexImage.image_eq_convexHull_ratCast`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/RationalSimplexImage.image_eq_convexHull_ratCast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For rational matrices A and B and rational right-hand side b on finite index sets, the real B-image of the fiber of Ax = b in the standard simplex is the real convex hull of the coordinatewise casts of finitely many rational vectors. A simplex point has nonnegative coordinates summing to one. On the support of each extreme point the equations have a unique solution, giving finitely many rational extreme points whose images generate the hull.

**Theorem 1.2 (A rational preimage for every rational image point).**

Lean statement: `D5/S3/Geometry/Convex/RationalSimplexImage.ratCast_mem_realImage_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Convex/RationalSimplexImage.ratCast_mem_realImage_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rational vector z has its real cast in the real B-image of the fiber if and only if z is the B-image of a rational point of the fiber. Append the target equations Bx = z to Ax = b. A nonempty real simplex fiber for these rational equations has a rational extreme point. The converse is coordinatewise casting.

## References

- Truth anchor: `D5/S3/Geometry/Convex/RationalSimplexImage.image_eq_convexHull_ratCast`
- Truth anchor: `D5/S3/Geometry/Convex/RationalSimplexImage.ratCast_mem_realImage_iff`

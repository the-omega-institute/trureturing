# Uniform strict separation across the first-activation window

## Abstract

The endpoint triangle characterizes strict separation by one signed weight vector.

**Theorem 1.1 (The endpoint triangle and the common signed separator).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ClockOffsetHull.attainable_hull_and_uniform_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ClockOffsetHull.attainable_hull_and_uniform_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real response scale J and positive command spacing d, the full-mass vector at t has coordinates J sinh(t) and J sinh(t+d). The attainable means are its multiples by a mass p between zero and one, with t between d and 3d. Their convex hull is the triangle with vertices zero and the full-mass vectors at d and 3d.

The endpoint coefficients are sinh(3d-t)/sinh(2d) and sinh(t-d)/sinh(2d). The hyperbolic addition formulas give the same interpolation in both coordinates. The coefficients are nonnegative and their sum is at most one. Scaling both by p leaves the remaining convex weight at zero. Each vertex is itself attainable.

For any closed coordinate box, one signed weight gives a strictly smaller pairing on every attainable mean than on every point in the box exactly when the box is disjoint from the triangle. The triangle is compact, and strict linear separation applies to it and the closed convex box. In the converse direction, a strict half-space containing the attainable means also contains their convex hull.

For the first paired commands with positive first rate s and offset radius b, put d=sb and t=s(2b+u) for offsets u between minus b and b. The model uses J equal to log(2) over sqrt(2) and requires every other activation to occur at least 4b after the first. One dormant cell can hold any unused mass. A box meeting the triangle can still fail exact fit by one common offset and one table. A sampled box requires a verified bound on both background-subtracted population means.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ClockOffsetHull.attainable_hull_and_uniform_separation`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/ClockOffsetSeparation](ClockOffsetSeparation.md)

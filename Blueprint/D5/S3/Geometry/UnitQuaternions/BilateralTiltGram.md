# Seven directional forms for bilateral gate differences

## Abstract

When two native gates agree on a scalar input, which imaginary input directions distinguish them?

A six-bit address specifies two Hurwitz units. The corresponding gate multiplies the input quaternion by the left unit and by the conjugate of the right unit. Compare outputs at a fixed choice of overall sign, using their squared Euclidean distance in the four real coordinates. Allowing both signs gives the two candidate distances used in a projective reading.

**Theorem 1.1 (Scalar coincidences reduce to seven real quadratic forms).**

$$comparisonLaw(negative, read(negative))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/BilateralTiltGram.bilateral_tilt_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare two distinct addresses on either sign sheet. At the scalar input one their squared output separation is either at least one or zero. In the zero case, one of seven particular quadratic forms gives their squared separation on every imaginary input (x,y,z). The same shape must work for every direction. All seven shapes and the unit scalar gap already occur using the ordinary signed comparison.

With u = (x,y,z), three shapes are four times the squared length of the projection of u perpendicular to a coordinate axis. The other four are 3 times the squared length of u minus the square of a signed sum of its coordinates. Reversing all signs in that sum preserves the shape. Its null line follows a body diagonal.

Double each Hurwitz unit to convert its coordinates to integers. This multiplies a gate output by four, so its squared norm or Gram product gains a factor sixteen. The scalar and imaginary basis readings then have exact integer arithmetic. Linearity of both real quaternion multiplications shows that the six Gram entries give the entire quadratic form on a changing imaginary input.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/BilateralTiltGram.bilateral_tilt_gram`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment](HurwitzEndpointMoment.md)

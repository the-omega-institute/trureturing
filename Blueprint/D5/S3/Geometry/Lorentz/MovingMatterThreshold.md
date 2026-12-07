# Curvature at the moving matter threshold

## Abstract

The explicit dispersions of a noncommuting two-species pencil have positive combined curvature at every stationary heavy–light split.

**Theorem 1.1 (Positive combined radial curvature at stationary splits).**

Lean statement: `D5/S3/Geometry/Lorentz/MovingMatterThreshold.stationary_split_nondegenerate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/MovingMatterThreshold.stationary_split_nondegenerate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The heavy and light energies are the explicit positive square roots for the mass-squared matrix with rows (147, 96) and (96, 121), divided by 64, and spatial gradient matrix diag(1/4, 3/4). Writing t for the squared radius minus 13/16, the squared energies are 5/2 plus t/2 plus or minus one quarter of the positive square root of t squared plus 36.

The second radial derivative of the light energy is positive at radius zero and negative at the positive square root of 85/16. At any nonnegative heavy radius p and real light coordinate q on the even radial extension, equal first derivatives imply strictly positive sum of the two second derivatives.

The light speed stays below 11/20 and its curvature exceeds minus 1/6. Equality of the speeds confines the heavy radius to a range where the heavy curvature exceeds 1/6. Exact polynomial identities verify the bounds using positive coefficients on the bounded interval and in shifted powers on the remaining half-line.

The formal certificate concerns these scalar energy derivatives. They enter the classical minimization of the mixed two-particle energy at fixed total momentum.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/MovingMatterThreshold.stationary_split_nondegenerate`

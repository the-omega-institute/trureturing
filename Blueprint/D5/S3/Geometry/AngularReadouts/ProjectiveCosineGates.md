# Linear independence of thresholded squared-cosine gates

## Abstract

Thresholded squared-cosine gates determine the coefficients at each projective direction.

**Theorem 1.1 (Independence indexed by projective directions).**

Lean statement: `D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates.linearIndependent_gate`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates.linearIndependent_gate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a real inner product space of dimension at least three, fix a threshold strictly between zero and one. A gate on nonzero queries subtracts the threshold from the squared cosine with its projective direction, then takes the maximum with zero. The resulting family of functions indexed by projective directions is linearly independent over the reals.

For each term of a finite relation, first normalize all directions to unit vectors. Choose a unit circle in the selected direction’s orthogonal complement so that every other direction has nonzero projection onto one of its axes. Adding the normal component places the circle at the selected threshold. Along a rational parametrization, every competing threshold equation has finitely many roots. This supplies a query on the selected threshold and off all the other thresholds.

Multiply all gates by the squared query norm and move through that query along the selected direction. The selected term has different one-sided derivatives. All other terms are differentiable near the crossing, so the selected coefficient must vanish. Applying this to each coefficient proves independence.

Finite gate totals therefore agree exactly when their projective multiplicities agree. A change of representative by a nonzero scalar preserves the squared cosine.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates.linearIndependent_gate`
- Dependency: [D5/S3/Geometry/AngularReadouts/SignedCosineRigidity](SignedCosineRigidity.md)

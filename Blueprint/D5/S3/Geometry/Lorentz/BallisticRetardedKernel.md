# The retarded radius and the moving-source denominator

## Abstract

A straight subluminal trajectory has one positive retarded radius.

**Theorem 1.1 (Positive retarded root and weighted distance).**

Lean statement: `D5/S3/Geometry/Lorentz/BallisticRetardedKernel.retarded_radius_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/BallisticRetardedKernel.retarded_radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write the light-cone equation using one minus the squared speed, the velocity projection on the present separation, and the squared separation. Completing the square and using the positive radius determines the sign of the square root.

The radius multiplied by the retarded change-of-variables determinant equals that square root. This gives the denominator used by the moving-source kernel. An independent replay encloses the differentiated kernel for a compact collisionless source. Experiment https://github.com/the-omega-institute/trureturing-experiments/pull/1923

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/BallisticRetardedKernel.retarded_radius_iff`

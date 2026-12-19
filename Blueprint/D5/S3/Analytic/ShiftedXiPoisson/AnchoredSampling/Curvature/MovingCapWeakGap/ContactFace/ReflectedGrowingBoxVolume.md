# Translated ellipses give a three-halves volume law

## Abstract

The growing-box volume of the quadratic reflected gates

**Theorem 1.1 (Leading volume and square-root error).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedGrowingBoxVolume.growing_model_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedGrowingBoxVolume.growing_model_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix A, G, a, k > 0 and a real normalized cutoff ℓ. For B > 0 define c±(u,b) = (Au² + Gb² ∓ 4kab − ℓ)/(2a) and clip each c± to [0,B]. Let M(B) integrate the absolute difference of the clipped thresholds over the base square [−B,B]². There are B₀ > 0 and C ≥ 0 such that for B ≥ B₀ the difference between M(B) and 16k(2a)^(3/2) B^(3/2)/(3G√A) has absolute value at most C√B.

Completing the square in b turns the model gates at each fixed inward coordinate v into translates of one ellipse. For large B the horizontal box walls lie outside those ellipses for every v in [0,B]. Slices with nonpositive level are empty. If the two centers are ±s and the horizontal intervals have half width r, their disagreement length is 4 min(s,r). The two bounds on the integral of that length reduce to shifted square-root integrals in v.

The constants may depend on ℓ. A statement for actual Hessian gates on boxes whose width grows with the contact parameters requires estimates along the selected growth of that width.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedGrowingBoxVolume.growing_model_mass`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedBoxVolume](ReflectedBoxVolume.md)

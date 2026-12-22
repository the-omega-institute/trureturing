# The quadratic slope envelope for a uniform cap

## Abstract

A uniform removal cap and a quadratic readout give an exact piecewise slope envelope.

**Theorem 1.1 (Two tails, one tail, and an exterior affine branch).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticUniform.quadratic_uniform_envelope`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticUniform.quadratic_uniform_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the carrier [−1,1] use the readout −t² and Lebesgue measure with positive density κ as the removal cap. For budget B ≥ 0 write m = min(B, 2κ), q = m/κ, r = 1 − q/2 and s = |b|. The attainable maximum uses the original budget, with equal addition and removal mass.

For s ≤ q the envelope is κs²/2 + 2κ(1−r³)/3. For q ≤ s ≤ 2 it is ms²/4 + κ(q−q²/2)s + κ(q−q²+q³/3). For 2 ≤ s it is m(s−1) + κ(q−q²/2)s + κ(q−q²+q³/3). The formulas agree at both thresholds and cover zero budget and saturation.

For a nonnegative slope, place the addition at the clipped vertex. The strict cutoff consists of the two tails outside the middle interval of radius r about the vertex while that middle interval fits in the carrier. The strict cutoff then becomes the right tail of length q. Each removes mass m and the cutoff certificate reduces to the restricted quadratic integral. Reflection preserves the cap and the value at the opposite slope.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticUniform.quadratic_uniform_envelope`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives](Derivatives.md)

# Capped readout bounds on compact support

## Abstract

Relaxing the positive additions preserves capped readout bounds on compact support.

**Theorem 1.1 (Exact upper bounds after relaxing additions).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedCompact.capped_readout_bound_iff_relaxed`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedCompact.capped_readout_bound_iff_relaxed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the finite reference measure have compact support on the real line. Assume the readout is continuous on the support and the baseline is nonnegative almost everywhere. A bound holds for every capped signed density conserving the mass and first moment precisely when it holds for the difference of positive measures of equal mass and first moment. The common mass is at most half the absolute-cost budget. The removal is dominated by the baseline measure and the addition is supported on the reference support.

The positive and negative parts of a density give a feasible measure pair. For the reverse direction, normalized restrictions to small neighborhoods approximate the moment vectors of individual support points. Convexity and integration extend the approximation to a probability measure.

At an interior mean, mixing with an absolutely continuous probability measure on the opposite side corrects the mean exactly. At an endpoint mean both measures concentrate at that endpoint, and the dominated removal provides an absolutely continuous replacement. Radon–Nikodym derivatives then give a feasible signed density with arbitrarily close readout and the original removal cap.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedCompact.capped_readout_bound_iff_relaxed`

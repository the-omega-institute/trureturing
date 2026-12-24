# Stability of a minimum on an oriented survival band

## Abstract

Reciprocal-weighted density error and the stability of a chosen band minimum.

**Theorem 1.1 (Tail gaps sufficient for retaining a minimizing threshold).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ResidualBandStability.stable_under_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ResidualBandStability.stable_under_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Orient the density so that it is nonnegative almost everywhere on the open band (l,r). Use its reciprocal-weighted measure on the open band and the signed slope b from the closed upper ray. At a proposed minimizing threshold q, the open tail must lie at least the error budget below b if q < r. The closed tail must lie at least the budget above b if l < q.

The shifted slopes give linear growth away from q by the error budget times the distance. The positive-part kernel bounds the change of a residual difference by the same distance times the integral of |e(w)/w|, where e is the signed density error. Thus q remains a minimum for all errors at or below the budget, including errors of either sign in the open band.

**Theorem 1.2 (The exact error budget with mass on the upper ray).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ResidualBandStability.stable_iff_tail_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ResidualBandStability.stable_iff_tail_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite Q with positive mass on [r,∞), both applicable gap bounds are also necessary. A signed constant on that ray leaves the open-band measure unchanged. Dividing the desired signed tilt by the integral of 1/w on the ray realizes that tilt at reciprocal error equal to its absolute value.

The two extreme tilts force the two shifted tail inequalities. At a closed endpoint only the direction into the band contributes a bound. When the endpoints coincide every perturbation retains the single threshold. Equality in a gap can allow additional minimizing thresholds.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ResidualBandStability.stable_iff_tail_budget`
- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ResidualBandStability.stable_under_budget`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/StopLossBandCrossing](StopLossBandCrossing.md)

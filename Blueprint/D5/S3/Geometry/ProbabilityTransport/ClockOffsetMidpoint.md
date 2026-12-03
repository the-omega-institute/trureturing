# Offset-specific certificates at the first activation

## Abstract

The first paired commands give an example with a separate certificate for every offset.

**Theorem 1.1 (Endpoint means defeat a common certificate).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/ClockOffsetMidpoint.endpoint_midpoint_pointwise_only`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/ClockOffsetMidpoint.endpoint_midpoint_pointwise_only` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use positive rates with a first cell, a positive offset radius b, and an activation gap of at least four b from the first cell to each other cell. Take the first cell's two fixed commands and the arithmetic mean of its two unit-mass readings at the allowed offset endpoints. At zero tolerance, no nonnegative normalized table with a single shared offset fits this mean. Each offset admits strict signed separation. Every fixed vector of weights fails at one endpoint.

Only the first cell contributes. Write d for its rate times b, t for its first command's shifted argument, and g for the positive gain. The readout has coordinates p times g times sinh(t) and p times g times sinh(t plus d), where p is the first cell's mass. The square of y minus cosh(d) times x, less sinh(d) squared times x squared, is then p squared times g squared times sinh(d) squared. Averaging the endpoint readings rescales the center by cosh(d), which is strictly greater than one. The resulting quadratic value exceeds the maximum for any allowed p. The one-offset separation theorem supplies signed weights at each offset. A fixed linear score averages its endpoint values and cannot strictly exceed both.

The 64 original first-prime rates meet the activation-gap assumption at b equal to ten to the power minus ten. This example concerns exact population means on two fixed commands. The population-mean reduction in the spectral model uses the critical-line conclusion supplied by D5.S3.Zeros.GRH.riemannHypothesis, with a common zero ordinate independent of the preparation.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/ClockOffsetMidpoint.endpoint_midpoint_pointwise_only`
- Dependency: [D5/S3/Geometry/ProbabilityTransport/ClockOffsetSeparation](ClockOffsetSeparation.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/FiniteRateDelayStability](FiniteRateDelayStability.md)
- Dependency: [D5/S3/Geometry/ProbabilityTransport/WindowAdaptiveBudget](WindowAdaptiveBudget.md)

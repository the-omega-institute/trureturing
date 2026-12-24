# Opposite changes of weight on two reference components

## Abstract

Asymmetric saturation on one reference component with compensation on another.

**Theorem 1.1 (Two probability laws within the same reference weight bounds).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/AsymmetricBandSaturation.asymmetric_band_saturation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/AsymmetricBandSaturation.asymmetric_band_saturation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a probability P be the sum of three finite measures R, L and H. Take nonnegative a, b and k with a ≤ 1, kb ≤ a, ka ≤ b and k L(univ) = H(univ). Put C = R + (1 − kb)L + (1 − a)H. The common measure C is finite. The laws C + k(a + b)L and C + (a + b)H are probabilities, each bounded below by (1 − a)P and above by (1 + b)P.

Expanding the two laws gives low and high coefficients (1 + ka, 1 − a) and (1 − kb, 1 + b). The mass balance cancels the increase and decrease in each law. Comparing each coefficient with the two endpoints gives the measure inequalities. The residuals over C have the same mass.

For restrictions to disjoint measurable bands, the two coefficients on H are the exact relative weights there. After an increasing scalar readout that orders the bands, the common part and equal residual masses provide the inputs for the exact ordered transport cost.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/AsymmetricBandSaturation.asymmetric_band_saturation`

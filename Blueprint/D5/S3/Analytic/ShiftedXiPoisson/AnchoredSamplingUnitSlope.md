# A strict comparison near unit scale

## Abstract

The left derivative of the sharp gap coefficient

**Theorem 1.1 (The endpoint slope lies between minus forty-two and minus forty-one).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUnitSlope.unit_gap_coefficient_left_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUnitSlope.unit_gap_coefficient_left_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the original three anchored readings with common absolute error and multiplicity cap three, let k(t) be the attained minimum of the extended normalized quadratic-gap quotient at 0 < t ≤ 1. The left limit of (k(t) − k(1))/(t − 1) belongs to (−42,−41). Consequently k(t) > k(1) for admissible scales sufficiently close to and below 1.

The optimizing ratio paths allow differentiation of the quotient off the diagonal. Stationarity at the gap minimizer cancels its velocity. The cost minimizer contributes its implicit derivative, whose mixed partial is identified by symmetry of the second derivative. Rational bounds on both optimizing ratios give the stated strict interval after clearing positive denominators.

The result compares the endpoint value with values in a left neighborhood. The size of that neighborhood and the comparison on the rest of the scale interval remain open.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUnitSlope.unit_gap_coefficient_left_derivative`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths](AnchoredSamplingOptimizerPaths.md)

# An attained affine dual for capped two-moment loss

## Abstract

A finite two-moment pairing with baseline caps and an absolute-cost budget has an attained affine dual.

**Theorem 1.1 (Equal attained primal and dual values).**

Lean statement: `D5/S3/Geometry/ProbabilityTransport/JointCappedDual.exists_primal_affine_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProbabilityTransport/JointCappedDual.exists_primal_affine_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite family of real times with arbitrary real readouts, take nonnegative baseline masses and a nonnegative budget. A signed perturbation preserves both moments, leaves each mass nonnegative, and has absolute cost bounded by the budget. Its maximum readout pairing equals an attained dual minimum.

Subtract an affine function of time from the readout. The resulting residual at every site must be at most a common nonnegative multiplier. The objective is the multiplier times the budget plus a sum of baseline-weighted penalties. At each site the penalty per unit mass is the positive part of minus the residual minus the multiplier.

Split each signed coordinate into positive and negative parts to use finite linear-programming duality. In the lifted dual, the baseline multipliers are minimized independently at the positive parts. The matching objective values and the pointwise upper bound prove both attainment claims. The proof allows repeated times.

## References

- Truth anchor: `D5/S3/Geometry/ProbabilityTransport/JointCappedDual.exists_primal_affine_dual`
- Dependency: [D5/S3/Analytic/Convexity/FiniteStrongDuality](../../Analytic/Convexity/FiniteStrongDuality.md)

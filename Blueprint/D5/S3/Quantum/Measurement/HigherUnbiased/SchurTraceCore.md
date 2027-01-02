# Schur trace and inverse-trace equality core

## Abstract

Complete projection summation, rectangular Gram resolvent traces, and exact weighted inverse-trace Cauchy equality.

The universal selected-sum proof (all-order extension of Designolle–Farkas Theorem 9, arXiv:2609.20728v1) averages actual diagonal Schur inverse traces. This native module proves the literal matrix completeness and Gram trace manipulations, and the finite weighted positive-eigenvalue Cauchy product and its pointwise scalar equality case. The abstract Gram Schur block inverse and all setting subset averages of the full physical theorem remain in the written all-order proof.

**Theorem 1.1 (Literal complete-projection Schur trace summation).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.schur_trace_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.schur_trace_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rectangular Gram term can be moved across the cyclic trace and the complete projection sum removes the outcome compression exactly. Unequal or zero outcome projections need no rank weights.

**Theorem 1.2 (Actual Gram resolvent trace conversion).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.gram_resolvent_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.gram_resolvent_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

From the literal matrix inverse equation one obtains the Gram-times-resolvent trace as x plus one times resolvent trace minus its block dimension.

**Theorem 1.3 (Weighted inverse trace Cauchy inequality).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_inverse_cauchy`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_inverse_cauchy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite positive spectrum with nonnegative weights has trace and inverse-trace product at least the square of its total weight. Zero weights are permitted.

**Theorem 1.4 (Exact pairwise square defect).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_cauchy_square_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_cauchy_square_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse-trace Cauchy deficit is half the sum of the nonnegative weighted squared eigenvalue differences divided by their positive pair product.

**Theorem 1.5 (Pointwise equality of all positive-weight eigenvalues).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_cauchy_equal_value`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_cauchy_equal_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of pairwise nonnegative squared differences vanishes only when every pair with positive weights has equal eigenvalues.

**Theorem 1.6 (Equality identifies the actual weighted scalar).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_equal_constant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_equal_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every positive-weight eigenvalue equals the ratio of the weighted trace to the total weight when Cauchy is an equality.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.gram_resolvent_trace`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.schur_trace_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_cauchy_equal_value`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_cauchy_square_identity`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_equal_constant`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurTraceCore.weighted_inverse_cauchy`

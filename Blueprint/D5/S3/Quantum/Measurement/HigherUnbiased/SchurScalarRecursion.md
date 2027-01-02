# All-order scalar Schur recurrence

## Abstract

All-length reciprocal comparison, final-zero contradiction, exact equality descent and simple-cycle scalar telescoping.

The written full all-order selected-sum proof converts positive diagonal Schur blocks to a scalar comparison recursion. This module proves the recurrence induction and equality descent for any formal polynomial evaluation sequence with the stated recurrence and signs, and the telescoping factor over a simple directed path. The literal padded-polynomial recurrence is linked by the companion PaddedSchurPolynomial module.

**Definition 1.1 (Formal resolvent trace target).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The target sequence is zero at size zero and m times alpha times the quotient of the previous and current polynomial values at positive size.

**Definition 1.2 (Actual Schur comparison denominator).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.denom`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.denom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The normalized average inverse-diagonal trace divides by alpha to give x plus m times alpha minus x plus one times the preceding mean resolvent trace.

**Definition 1.3 (Formal scalar polynomial recurrence condition).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.Formal`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.Formal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The formal evaluation sequence starts at one and x and obeys the exact three-term recurrence.

**Theorem 1.4 (Formal target denominator ratio).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target_denom`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target_denom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dividing the scalar polynomial recurrence yields the ratio of consecutive polynomial values.

**Theorem 1.5 (Formal reciprocal comparison step).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target_step`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The next formal trace target is the positive-count numerator divided by the formal denominator.

**Theorem 1.6 (One scalar Schur comparison step).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.lower_step`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.lower_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The denominator decreases when preceding actual mean trace increases; reciprocal order gives the next lower bound.

**Theorem 1.7 (All proper trace lower bounds).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.recurrence_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.recurrence_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induction in the number of settings propagates the scalar lower bound for every proper subset size.

**Theorem 1.8 (Final formal root rules out positive Schur trace).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.final_denominator_nonpositive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.final_denominator_nonpositive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a zero final polynomial value the actual denominator is nonpositive, contradicting the strict comparison assumption if positive.

**Theorem 1.9 (Strict reciprocal equality descent).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.equality_step`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.equality_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality at the later trace forces equality of the preceding trace by strict reciprocal monotonicity.

**Theorem 1.10 (Equality fixes every proper average trace).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.final_trace_equality`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.final_trace_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonnegative final Schur denominator at the formal root forces equality in every preceding step.

**Theorem 1.11 (Actual trace product supplies the reciprocal step).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.step_from_trace_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.step_from_trace_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite averaged inverse-trace Cauchy product gives exactly the scalar comparison inequality after normalizing block count and mean dimension.

**Theorem 1.12 (Scalar directed-path factors telescope).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.scalar_path_telescope`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.scalar_path_telescope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A product of consecutive polynomial ratios over any finite path telescopes exactly to the endpoint ratio, for nonzero proper values.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.Formal`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.denom`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.equality_step`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.final_denominator_nonpositive`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.final_trace_equality`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.lower_step`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.recurrence_lower`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.scalar_path_telescope`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.step_from_trace_product`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target_denom`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion.target_step`

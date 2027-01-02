# Literal all-order Schur spectral polynomial

## Abstract

Protected padded spectral polynomial: exact three-term and cycle recurrences, real evaluation and scalar final contradiction/equality.

This native module uses the actual protected StructuralCore.paddedCentered polynomial and its Appell derivative, rather than an invented scalar sequence. It proves both recurrences for every natural setting count and nonzero outcome count, including settings greater than outcomes, and connects real evaluation to the general Schur trace comparison. The all-order physical block inverse construction, largest-root sign argument, and directed noncommutative simple-cycle expansion remain part of the written proof, not claimed native here.

**Definition 1.1 (Literal padded coefficient).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficient is the signed choose factor times the descending factorial of the outcome count divided by its power.

**Theorem 1.2 (Exact descending factorial recurrence in rational coefficients).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.descFactorial_cast_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.descFactorial_cast_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity remains valid even when the index exceeds the outcome count because the descending factorial is then zero.

**Theorem 1.3 (Constant-index coefficient).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zeroth signed coefficient is one.

**Theorem 1.4 (Coefficient beyond setting count vanishes).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_past_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_past_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The choose factor vanishes past its degree.

**Theorem 1.5 (Pascal step with descending factorial).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_step`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The next setting coefficient splits into a preceding coefficient and the adjacent signed coefficient weighted by the remaining falling factor.

**Theorem 1.6 (Protected padded polynomial as the literal sum).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The auxiliary coefficient notation is definitionally the protected polynomial, not a new model.

**Theorem 1.7 (Shifted coefficient sum identity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_shift_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_shift_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shift the index and multiply by X plus one, handling the zero endpoint exactly.

**Theorem 1.8 (Exact successor polynomial by Pascal expansion).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_succ_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_succ_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The preceding polynomial multiplied by X plus one is corrected by the falling-factor coefficient sum.

**Theorem 1.9 (Exact weighted derivative sum).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_mul_deriv`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_mul_deriv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Differentiating the powers and multiplying by X plus one supplies their nonnegative integer degree weights.

**Theorem 1.10 (Successor polynomial and derivative).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_linear_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_linear_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Convert the Pascal correction to a scalar polynomial multiple and its derivative.

**Theorem 1.11 (Literal all-order three-term Schur recurrence).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_schur_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_schur_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected Appell identity gives the exact recurrence used in the average diagonal trace induction.

**Theorem 1.12 (Padded polynomial initial size zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal polynomial at size zero is one.

**Theorem 1.13 (Padded polynomial initial size one).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal shifted polynomial at size one is X.

**Definition 1.14 (Literal simple-cycle scalar tail).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the falling-factor weights times earlier polynomial values over all positive intermediate path lengths.

**Theorem 1.15 (Empty simple-cycle tail).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The size-zero cycle tail is zero.

**Theorem 1.16 (Successor cycle tail identity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split off the first path length and use the exact descending-factorial recurrence.

**Theorem 1.17 (Literal all-order simple-cycle recurrence).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_cycle_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_cycle_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three-term recurrence and tail induction give the scalar cycle-isolation identity for every setting count.

**Definition 1.18 (Actual real padded-polynomial evaluation).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.pVal`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.pVal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate the protected rational polynomial by the real rational-cast homomorphism.

**Theorem 1.19 (Literal evaluation satisfies the scalar recurrence).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.pVal_formal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.pVal_formal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The initial values and exact three-term polynomial recurrence transfer to real evaluation.

**Theorem 1.20 (Final contradiction for actual padded values).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_denominator_nonpositive`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_denominator_nonpositive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar induction applies to the actual polynomial evaluation, with positive proper values and a final root as explicit hypotheses.

**Theorem 1.21 (Actual padded values force backward equality).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_trace_equality`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_trace_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the final root the concrete polynomial target forces equality throughout the proper trace recursion.

**Theorem 1.22 (Actual polynomial and trace-product contradiction).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_from_trace_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_from_trace_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inverse-trace product premise yields the scalar recurrence step and thus the nonpositive final denominator for the actual padded polynomial.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_past_degree`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_step`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.coeff_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail_succ`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.cycleTail_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.descFactorial_cast_succ`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.pVal`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.pVal_formal`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_cycle_recurrence`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_denominator_nonpositive`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_from_trace_product`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_final_trace_equality`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_linear_derivative`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_mul_deriv`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_one`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_schur_recurrence`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_shift_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_succ_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/PaddedSchurPolynomial.padded_zero`
- Dependency: [D5/S3/Quantum/Measurement/HigherUnbiased/SchurScalarRecursion](SchurScalarRecursion.md)
- Dependency: [D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore](StructuralCore.md)

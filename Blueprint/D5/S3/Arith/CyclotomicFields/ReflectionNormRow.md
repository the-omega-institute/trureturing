# The local wild jet and Newton trace determine the finite golden-target test

## Abstract

The local wild jet and Newton trace determine the finite golden-target test.

**Theorem 1.1 (The common calibrated first jet yields the divided translated norm residue).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionNormRow.trace_jet_norm_row`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionNormRow.trace_jet_norm_row` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a prime p≥3 use the actual dual-number algebra over ZMod p. Suppose the supplied rotated units agree in that quotient, their integer coefficient sum is −1, and their product is the power k of the calibrated square-zero unit 1+cal ε. Then the divided trace of w−1 equals −cal·k. With the precise Newton power-sum and norm-one hypotheses of the trace-row theorem, plus e(p)=p n mod p², s(1)=p t mod p², and t mod p equal to this dual-number trace, cancelling p in the congruence yields n mod p=cal·k. This uses the same integer exponent, divided norm and divided trace throughout.

**Theorem 1.2 (One common nonzero realized-jet calibration supplies the exact finite norm-row test).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionNormRow.trace_calibrated_row_criterion`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionNormRow.trace_calibrated_row_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a finite gold row and a certificate of the foregoing quotient, trace and norm hypotheses for each column with the same nonzero calibration, the coefficients attain unit golden total and zero divided translated norm total exactly when one column has zero reduced exponent and nonzero gold entry or two columns have nonzero gold/exponent determinant. The field application identifies the actual multiplication determinant of u−1, divided trace modulo p, and common normalized uniformizer with the certified local data, and the full global unit image with the finite span.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionNormRow.trace_calibrated_row_criterion`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionNormRow.trace_jet_norm_row`
- Dependency: [D5/S3/Arith/CyclotomicFields/ReflectionTraceCalibration](ReflectionTraceCalibration.md)
- Dependency: [D5/S3/Arith/CyclotomicFields/ReflectionTraceRow](ReflectionTraceRow.md)
- Dependency: [D5/S3/Arith/CyclotomicFields/ReflectionTwoResidues](ReflectionTwoResidues.md)
- Dependency: [D5/S3/Arith/CyclotomicFields/ReflectionWildJet](ReflectionWildJet.md)

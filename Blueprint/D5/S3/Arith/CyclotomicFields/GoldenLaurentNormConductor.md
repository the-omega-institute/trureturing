# Finite Laurent norm-conductor coefficient identities

## Abstract

GoldenLaurentNormConductor

**Definition 1.1 (Finite Laurent divisor readout).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.divisorReadout`

*Formalization.* `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.divisorReadout` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The readout is the index times the sum of coefficients at multiples of that index.

**Theorem 1.2 (Finite Laurent coefficient trace).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_laurent_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_laurent_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full primitive-root trace of a finite coefficient sum equals the divisor readout.

**Definition 1.3 (Normalized finite logarithmic coefficients).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.logCoefficientVector`

*Formalization.* `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.logCoefficientVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given power coefficients and signed denominator-unit factors, each finite coefficient is the sum of its p-power-weighted logarithmic terms.

**Theorem 1.4 (Exact simultaneous coefficient truncation).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_vector_truncate`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_vector_truncate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every normalized logarithmic coefficient at truncation order at least k is equal modulo p to the power k to the coefficient at order k.

**Theorem 1.5 (Exact divisor readout truncation).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_readout_truncate`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_readout_truncate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All divisor readouts of the normalized coefficient vector agree with those at truncation order k.

**Theorem 1.6 (Exceptional fundamental index vanishes).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_exceptional_redundant`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_exceptional_redundant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exceptional index p to the power s plus one has zero readout for every truncation order at least k, provided k is at most s plus one.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.divisorReadout`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_laurent_trace`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_exceptional_redundant`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_readout_truncate`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.finite_log_vector_truncate`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenLaurentNormConductor.logCoefficientVector`

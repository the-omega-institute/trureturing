# Realification preserves the table with twice the child dimension

## Abstract

Realification preserves the table with twice the child dimension

**Theorem 1.1 (Realification preserves the table with twice the child dimension).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realify_density`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realify_density` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real matrix of complex multiplication preserves positivity. The same factor multiplies the squared block norms and the purity.

**Theorem 1.2 (The explicit trace-one realification preserves the table).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realified_density_reading`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realified_density_reading` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with a positive semidefinite trace-one matrix. Realify each complex entry as a two-by-two real block and divide the full matrix by two. The chosen index equivalence keeps the parent labels fixed. The resulting matrix is positive semidefinite, has trace one and has the same normalized reading.

**Theorem 1.3 (An integer block lift doubles the given denominator).**

Lean statement: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realified_density_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realified_density_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each Gaussian integer supplies its real and imaginary coordinates for the four entries of the realification block. Division by two makes the new denominator twice the given Gaussian denominator.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realified_density_budget`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realified_density_reading`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RetainedChildReadout/Realification.realify_density`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/DensityReading](DensityReading.md)

# Odd point multiplicities and orthogonal rows

## Abstract

Recovering a subfamily from unused points.

**Theorem 1.1 (Outside rows meet unused points oddly).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery.unused_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery.unused_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume odd row sizes and even intersections of distinct rows. If every used point occurs oddly in the selected rows, summing intersections modulo two shows that each outside row contains an odd number of unused points.

**Theorem 1.2 (Exact recovery).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery.unused_recovery`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery.unused_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected rows are exactly the ambient rows contained in their union. Equivalently they are the rows avoiding all unused points.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery.unused_parity`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/UnusedRecovery.unused_recovery`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity](OddMultiplicity.md)

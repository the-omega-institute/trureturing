# A parity restriction on quotient rows

## Abstract

Binary signs on an involution quotient.

**Theorem 1.1 (Choosing lifts gives a signing).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning.quotient_signing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning.quotient_signing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose one lift of each point and block orbit. If the relative signs at two common point orbits agree, a translate of one block meets the other in two points, contradicting linearity.

**Theorem 1.2 (Odd multiplicities force even pair counts).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning.quotient_subfamily_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning.quotient_subfamily_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict the signing to any subfamily in which every used point occurs an odd number of times. The number of unordered row pairs must be even.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning.quotient_signing`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientSigning.quotient_subfamily_parity`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OddMultiplicity](OddMultiplicity.md)

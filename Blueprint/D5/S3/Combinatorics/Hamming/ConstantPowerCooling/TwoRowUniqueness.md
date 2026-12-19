# Uniqueness in every biplane with 56 points

## Abstract

Four rows determine the missing pair.

**Theorem 1.1 (At most one unordered completion).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.two_row_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.two_row_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a completed set of six rows. Ten points occur three times. Counting incidences and pairs of incidences shows that each selected row contains five of these points and every outside row contains at most two. Removing two rows leaves six triple points of multiplicity two. Any new completion must cover them, so it shares a row with the original pair. Single-row uniqueness forces the other row.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.two_row_unique`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion](TwoRowCompletion.md)

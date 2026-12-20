# Uniqueness in every biplane with 56 points

## Abstract

Four rows determine the missing pair.

**Theorem 1.1 (At most one unordered completion).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.two_row_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.two_row_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a completed set of six rows. Ten points occur three times. Counting incidences and pairs of incidences shows that each selected row contains five of these points and every outside row contains at most two. Removing two rows leaves six triple points of multiplicity two. Any new completion must cover them, so it shares a row with the original pair. Single-row uniqueness forces the other row.

**Theorem 1.2 (Seven possible extensions of three concurrent rows).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.concurrent_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.concurrent_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the second intersection of the first two rows. Eleven rows contain this point. Exclude the two fixed rows and the two diagonals joining it to the other second intersections. The link of a selected row cannot contain a triangle, and an outside row contains at most two triple points, so these exclusions are distinct. Each remaining row determines at most one extension by four-row uniqueness.

**Theorem 1.3 (Six extensions force a seventh).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.six_force_seventh`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.six_force_seventh` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of six extensions has six new triple points and shares at most one with each other extension. Pick one exclusive point per extension. The three unused rows cover each chosen point at least twice. Together with the fixed rows they have ten points of multiplicity at least three, exhausting the pair intersections and forcing odd use.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.concurrent_bound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.six_force_seventh`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowUniqueness.two_row_unique`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion](TwoRowCompletion.md)

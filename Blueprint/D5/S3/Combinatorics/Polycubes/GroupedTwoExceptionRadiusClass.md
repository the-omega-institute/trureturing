# The even radii with a two-point rounding gap

## Abstract

For a fixed even-radius two-exception cover, the positive even radii with a two-point gap form either the empty set or the odd multiples of one even radius.

**Theorem 1.1 (A single radius determines all positive even two-point gaps).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusClass.gap_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusClass.gap_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite cover, a complete nonempty row order and two distinct occupied membership patterns. All other patterns change at most twice between adjacent rows. Let the attained real optimum at radius two be a. The real optimum at radius twice h is h times a.

A two-point gap forces the real optimum to be an even integer. If this ever occurs, take the least positive d for which d times a is an even integer. Division with remainder proves that every admissible half-radius is a multiple of d. The tight-row theorem bounds the gap by two, so at radius twice d the gap is either zero or two.

An integer optimizer at radius twice d scales to every multiple. If there is a two-point gap at radius twice d, the radius-multiple law gives a gap of two exactly at its positive odd multiples.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusClass.gap_period`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusMultiples](GroupedTwoExceptionRadiusMultiples.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionTightRows](GroupedTwoExceptionTightRows.md)

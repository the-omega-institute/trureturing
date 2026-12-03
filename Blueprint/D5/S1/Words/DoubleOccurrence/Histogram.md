# The Finite Template Histogram

## Abstract

The finite histogram counts the accepted templates with two to four pairs.

**Theorem 1.1 (Two pairs).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Histogram.row_two`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/Histogram.row_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For zero through four long pairs the counts are 1, 8, 10, 0 and 0.

**Theorem 1.2 (Three pairs).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Histogram.row_three`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/Histogram.row_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For zero through four long pairs the counts are 4, 32, 56, 28 and 0.

**Theorem 1.3 (Four pairs).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Histogram.row_four`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/Histogram.row_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For zero through four long pairs the counts are 4, 24, 50, 44 and 14. Partition by the partner of slot zero to evaluate seven finite branches.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/Histogram.row_four`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/Histogram.row_three`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/Histogram.row_two`
- Dependency: [D5/S1/Words/DoubleOccurrence/FiniteEnumeration](FiniteEnumeration.md)

# Two incidence counts

## Abstract

Column parameters from the intersections of quotient rows.

**Theorem 1.1 (Column degree moments of a row subfamily).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns.row_moments`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns.row_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the degrees by counting incidences. Their squares count ordered row intersections, including the eleven diagonal incidences for each row.

**Theorem 1.2 (Every pair of columns meets twice).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns.quotient_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns.quotient_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Across all 56 rows the degrees sum to 616 and their squares sum to 6776. Equality in the mean square bound gives degree eleven. Restrict to the eleven rows through a point and remove that point. The remaining 55 degrees sum to 110 and their squares to 220, forcing every degree to be two.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns.quotient_columns`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/QuotientColumns.row_moments`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient](InvolutionQuotient.md)

# The exact common seven-axis radius period

## Abstract

The least positive common eventual radius step on seven bilateral axes is 5040.

**Theorem 1.1 (Common half-steps are multiples of 2520).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisExactPeriod.physical_common_period_seven_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisExactPeriod.physical_common_period_seven_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A natural half-step p admits one eventual onset that works for every reachable wall-free rectangle with seven indexed bilateral axes, distance at least seven and a complete listing of an exact cover if and only if 2520 divides p. For each such rectangle and cover, at every odd radius 2n + 1 at or beyond that onset, the errors are equal at the respective least attainable ticks for widths 2n + 2 and 2(n + p) + 2.

Three threshold covers force half-step factors seven, eight and nine. At one radius residue in each cover, a weighted sum of row scores forces tight rows and hence an even coordinate at any grid score close enough to the real optimum. At another residue, odd grid labels attain a score within two of the real optimum. A common period must preserve these unequal floor gaps.

The six-axis period theorem supplies the additional factor 60. The least common multiple of 60, 7, 8 and 9 is 2520. The established radius step 5040 preserves the gaps from the explicit onset. Iterating that equality supplies every multiple.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisExactPeriod.physical_common_period_seven_iff`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift](CommonPeriodAxisLift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisBinaryMinorPeriod](SevenAxisBinaryMinorPeriod.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisStep120](SevenAxisStep120.md)

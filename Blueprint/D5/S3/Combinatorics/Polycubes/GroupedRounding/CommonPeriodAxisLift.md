# Common periods under deletion of an axis

## Abstract

Common eventual odd-radius steps descend to smaller axis counts.

**Theorem 1.1 (A common period descends one axis).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift.physical_common_period_of_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift.physical_common_period_of_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a shift of 2p in the radius works from a common starting index for every reachable exact cover on k + 1 bilateral axes, it works for every such cover on k axes. Both statements compare the errors at the least attainable ticks and require the target distance to be at least the number of bilateral axes. Give the new axis zero threshold weight and omit it from all cover rows. At each odd radius the real and grid scores both decrease by one, so the floor gap is unchanged.

**Theorem 1.2 (A necessary divisor in every dimension at least six).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift.every_common_period_above_six_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift.every_common_period_above_six_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For at least six bilateral axes, every common eventual radius shift 2p is divisible by 120. Descent to six axes gives the necessary factor using the exact six-axis classification.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift.every_common_period_above_six_dvd`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/CommonPeriodAxisLift.physical_common_period_of_succ`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisCountCutoff](AxisCountCutoff.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisExactPeriod](SixAxisExactPeriod.md)

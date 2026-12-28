# Four axes have zero grouped floor discrepancy

## Abstract

Every complete four-axis cover has zero grouped floor discrepancy.

**Theorem 1.1 (Four-axis covers at every natural radius).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset.four_axis_floorGap_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset.four_axis_floorGap_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a nonempty row listing contain every member of a finite cover on four axes. Repeated rows are allowed. At any natural radius the floor of half the difference between the real and parity-grid optimal scores is zero.

Expand each real group label into equal axis labels. The axis labels lie between the radius parity and the radius. Conversely, summing parity-grid axis labels over their groups gives allowed grouped labels and preserves the signed row scores.

Use the inclusion-minimal rows to construct a single grid witness. Every original row contains one of these rows and has at least its score because the axis labels are nonnegative. The four-axis antichains split into families of at most three rows, uniform-rank families, and two complementary mixed-rank stars. A family of at least four pairs contains a disjoint pair.

The few-row rounding theorem handles up to three rows. Constant grid labels suffice in the uniform-rank cases and for the star with a singleton. In the complementary star, set the pivot label to the radius and round the common leaf label up from half the radius to the parity grid. The resulting score loses at most three halves. Grid feasibility in the real box bounds the difference from below by zero, so taking half and flooring gives zero.

**Theorem 1.2 (Least uniform cutoff through four bilateral axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset.physical_cutoff_through_four_axes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset.physical_cutoff_through_four_axes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare the discrepancies at odd starting radius r and at r+4, measured from the least attainable ticks. The rectangles are reachable, their distance is at least the number of bilateral axes, and the row listing is complete and exact. A distinguished occupied pattern differs from its value in the first row somewhere, and every other pattern changes at most twice. The finite cutoff criterion reduces each comparison to grouped floor gaps. These are zero on four axes. Together with the theorem through three axes, this gives zero as the least natural cutoff through four axes.

The five-axis example has a positive grouped discrepancy at radius three. A positive discrepancy is compatible with a periodic discrepancy. The result leaves the least uniform cutoff in general dimension open.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset.four_axis_floorGap_eq_zero`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset.physical_cutoff_through_four_axes`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual](OddRadiusOneExceptionEventual.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionPeriod](OddRadiusOneExceptionPeriod.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset](SmallOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ParityScoreRounding](../ParityScoreRounding.md)

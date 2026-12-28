# The odd-radius period and a uniform threshold with one exceptional pattern

## Abstract

With one varying exceptional membership pattern, the odd-radius score gap and timing discrepancy repeat every four radii above a uniform linear threshold.

**Theorem 1.1 (Every attainable grid threshold is feasible in the real box).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grid_threshold_real`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grid_threshold_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complete cover listing identifies a grid score with reflected integer counts. Cast the counts to the real box and undo the root reflection to obtain a witness for the same real threshold.

**Theorem 1.2 (The exact score gap repeats on odd radii from 32k+48).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grouped_gap_mod_four_above`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grouped_gap_mod_four_above` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a complete nonempty row listing on k axes and a designated occupied membership pattern that differs from the root somewhere in the listing. Every other occupied pattern changes at most twice. The difference between the real and grid optima at any odd radius r at least 32k+48 equals the difference at r+4.

For each odd residue class modulo four, the pair costs are affine in the number of four-radius steps. The intercepts are bounded in absolute value by 3k+4. An integer slope difference of at least one outweighs the difference of any two intercepts once the parameter reaches twice the intercept bound. This applies to all three pair classes. The even pair slopes make the half-average slope integral, so its floor affects only the intercept.

Clipping and taking the maximum over the integer residues preserve affine behavior by 8k+12 four-radius steps. A grid score is feasible in the real box, and the real score exceeds the grid optimum by at most three. A bounded difference between the two affine tails forces equal slopes.

**Theorem 1.3 (The physical floor discrepancy equals the grouped floor gap).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_gap_eq_grouped_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_gap_eq_grouped_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a complete feasible cover of the positive-set family of a rectangle. Identify the k axes of the cover with the bilateral axes, require a nonempty sign family and distance at least k, and use the least attainable tick at width r+1.

At any radius r, the integer timing equation writes the exact grid numerator as twice the least tick. Subtracting that tick from the floored real time gives the floor of half the real-minus-grid grouped score. The identity needs no conditions on the order of membership changes.

**Theorem 1.4 (The real-floor delay repeats with the same threshold).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_floor_mod_four_above`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_floor_mod_four_above` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a reachable wall-free rectangle with distance at least the number k of bilateral axes. Match the numbered axes to those bilateral axes. Each row must be feasible and every feasible positive set must contain a row. Keep the complete row listing and one varying exception conditions.

The least attainable tick exists at each width r+1. The integer timing identity identifies twice that tick with the grid-score numerator. Replacing the grid optimum by the real optimum and flooring adds the floor of half the score difference. The resulting error is unchanged from r to r+4 at every odd r at least 32k+48.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grid_threshold_real`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grouped_gap_mod_four_above`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_floor_mod_four_above`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_gap_eq_grouped_gap`
- Dependency: [D5/S3/Combinatorics/Polycubes/ComplementaryFillShift](../ComplementaryFillShift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FillTimePeriodicity](../FillTimePeriodicity.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](../GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionOptima](OneExceptionOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionResidueLoss](OneExceptionResidueLoss.md)

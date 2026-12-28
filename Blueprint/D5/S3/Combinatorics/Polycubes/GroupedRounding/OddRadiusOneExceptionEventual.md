# The odd-radius period and a uniform threshold with one exceptional pattern

## Abstract

With one varying exceptional membership pattern, the odd-radius score gap and timing discrepancy repeat every four radii above a uniform linear threshold.

**Theorem 1.1 (The exact score gap repeats on odd radii from 32k+48).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grouped_gap_mod_four_above`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grouped_gap_mod_four_above` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a complete nonempty row listing on k axes and a designated occupied membership pattern that differs from the root somewhere in the listing. Every other occupied pattern changes at most twice. The difference between the real and grid optima at any odd radius r at least 32k+48 equals the difference at r+4.

For each odd residue class modulo four, the pair costs are affine in the number of four-radius steps. The intercepts are bounded in absolute value by 3k+4. An integer slope difference of at least one outweighs the difference of any two intercepts once the parameter reaches twice the intercept bound. This applies to all three pair classes. The even pair slopes make the half-average slope integral, so its floor affects only the intercept.

Clipping and taking the maximum over the integer residues preserve affine behavior by 8k+12 four-radius steps. A grid score is feasible in the real box, and the real score exceeds the grid optimum by at most three. A bounded difference between the two affine tails forces equal slopes.

**Theorem 1.2 (The real-floor delay repeats with the same threshold).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_floor_mod_four_above`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_floor_mod_four_above` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a reachable wall-free rectangle with distance at least the number k of bilateral axes. Match the numbered axes to those bilateral axes. Each row must be feasible and every feasible positive set must contain a row. Keep the complete row listing and one varying exception conditions.

The least attainable tick exists at each width r+1. The integer timing identity identifies twice that tick with the grid-score numerator. Replacing the grid optimum by the real optimum and flooring adds the floor of half the score difference. The resulting error is unchanged from r to r+4 at every odd r at least 32k+48.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.grouped_gap_mod_four_above`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual.physical_floor_mod_four_above`
- Dependency: [D5/S3/Combinatorics/Polycubes/ComplementaryFillShift](../ComplementaryFillShift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FillTimePeriodicity](../FillTimePeriodicity.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedFillTick](../GroupedFillTick.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionOptima](OneExceptionOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionResidueLoss](OneExceptionResidueLoss.md)

# The Least Common Width Shift for Four-Row Covers

## Abstract

The integer radius-two optimum gives the exact four-width increment.

**Theorem 1.1 (A four-width step for four-row covers).**

Lean statement: `D5/S3/Combinatorics/Polycubes/FourRowCommonWidthShift.common_step_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FourRowCommonWidthShift.common_step_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a wall-free rectangle in the whole-block source model. Let k be the bilateral axis count and take a reachable nearest coarse Manhattan distance D at least k. A nonempty family of at most four feasible positive sets covers the feasible positive sets by inclusion. The least full-target tick gains a constant integer under a four-width shift at every positive odd width and at every width at least 3kM+1, where M is the least common multiple of 1 through (k+1) factorial.

The grouped real optimum at radius two is integral by the four-row rounding split. If its value is U, the scaled optimum at radius 2j is jU. The even-floor theorem therefore gives the grid score as twice the floor of jU/2. Increasing j by two increases that score by exactly 2U. The least-tick identity gives the claimed gain at odd widths.

Concatenating an optimal radius-four probe gives a lower bound by the same gain at every positive width. The twelve-width recurrence has three times this gain, as measured at width one. At or above the cutoff the sum of three consecutive four-width gains equals three times their common lower bound, so each equals the bound.

**Theorem 1.2 (Four is the least positive common eventual shift).**

Lean statement: `D5/S3/Combinatorics/Polycubes/FourRowCommonWidthShift.common_width_shift_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FourRowCommonWidthShift.common_width_shift_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A natural width shift works eventually for every rectangle in the stated class exactly when four divides it. The gain and starting width may depend on each rectangle.

The four-width recurrence iterates to every multiple. For necessity, take left margins (1,1,1,1), right margins (3,2,2,2), and D=7. This rectangle has the star-and-triple inclusion cover, and the least tick at width 1+4j is 7+21j. Comparing four steps of a candidate shift q with q steps along this sequence gives 4a=21q for the tail gain a, forcing four to divide q.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FourRowCommonWidthShift.common_step_four`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/FourRowCommonWidthShift.common_width_shift_iff`
- Dependency: [D5/S3/Combinatorics/Polycubes/FamilyFillParity](FamilyFillParity.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowCommonWidthShift](FiveRowCommonWidthShift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowEvenRadius](FiveRowEvenRadius.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowEvenRadius](FourRowEvenRadius.md)

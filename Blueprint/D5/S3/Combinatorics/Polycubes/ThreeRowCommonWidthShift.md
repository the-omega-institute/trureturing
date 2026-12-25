# The Least Common Width Shift for Three-Row Covers

## Abstract

A nonempty cover by at most three feasible rows makes the even-radius score attainable on the grid.

**Theorem 1.1 (A two-width step for three-row covers).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThreeRowCommonWidthShift.common_step_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThreeRowCommonWidthShift.common_step_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a wall-free rectangle and minimize the tick for filling the entire target from a family of whole source blocks at fixed nearest coarse Manhattan distance D. Let k count bilateral axes and require D at least k. Use the aligned sign selecting the larger margin on each bilateral axis, with ties oriented to the right. Take a nonempty family of at most three feasible positive sets. Every feasible positive set contains a member of this family.

A width step of two has the same tick gain at every positive odd width and every width at least 3kM+1, where M is the least common multiple of 1 through (k+1) factorial. The gain is the least tick at width three minus the least tick at width one.

A nonzero even-radius rounding loss requires three interior grouped coordinates. An extreme point with three interior coordinates requires at least four tight rows. With at most three rows the exact grouped optimum is attained on the original grid. Scaling the even-radius optimum gives its linear growth. Appending a radius-two optimal probe gives a one-sided increment at every positive width. The prior twelve-width recurrence fixes the gain on the tail and forces equality along the two-width step.

**Theorem 1.2 (Two is the least positive common eventual shift).**

Lean statement: `D5/S3/Combinatorics/Polycubes/ThreeRowCommonWidthShift.common_width_shift_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ThreeRowCommonWidthShift.common_width_shift_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A natural width step works eventually for every fixed rectangle in this class exactly when the step is even. The gain and starting width may depend on the rectangle.

The two-width recurrence iterates to all even steps. The complementary two-row rectangle with left margins (1,1,1), right margins (3,2,2) and D=5 belongs to the class. Its odd and even stabilized branches have different constants, which excludes every odd common step.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThreeRowCommonWidthShift.common_step_two`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/ThreeRowCommonWidthShift.common_width_shift_iff`
- Dependency: [D5/S3/Combinatorics/Polycubes/ComplementaryMarginOnset](ComplementaryMarginOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowCommonWidthShift](FiveRowCommonWidthShift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowEvenRadius](FiveRowEvenRadius.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowEvenRadius](FourRowEvenRadius.md)

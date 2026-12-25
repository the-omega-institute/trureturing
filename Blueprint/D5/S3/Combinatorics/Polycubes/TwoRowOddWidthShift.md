# Odd Width Shifts for Two-Row Covers

## Abstract

An odd width shift is affine on the tail exactly when the parity branches have equal constants.

**Theorem 1.1 (When an odd shift has a constant tick gain).**

Lean statement: `D5/S3/Combinatorics/Polycubes/TwoRowOddWidthShift.two_row_odd_width_shift_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/TwoRowOddWidthShift.two_row_odd_width_shift_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a wall-free whole-block rectangle. On each bilateral axis assign the positive sign to the larger margin, choosing the right margin at a tie. A direction is feasible when the sum of its signs times the absolute margin gaps is at least 2D-B. Here D is nearest coarse Manhattan distance and B sums both margins of each bilateral axis and twice the available margin of each other axis.

Suppose every feasible positive set contains at least one of two incomparable feasible positive sets. Let m be the larger exclusive size, n the number of bilateral axes outside both sets, k the bilateral count and c the common count. For a positive odd shift q, a constant gain g in the minimum full tick works at every width from K exactly when n is zero, m is odd, K is at least m and twice g equals q times 2D-k+c.

Starting from width one, the exact two-step recurrence gives the even-radius tick branch. The exact odd-grid optimum gives the other branch. After subtracting the common linear term from twice the tick, the stabilized constants differ by n plus the parity remainder of m+1. An odd shift exchanges the two branches. A constant odd-shift gain also gives a recurrence for twice that shift at the same starting width, so the even-shift onset supplies the necessary cutoff.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/TwoRowOddWidthShift.two_row_odd_width_shift_iff`
- Dependency: [D5/S3/Combinatorics/Polycubes/ComplementaryFillShift](ComplementaryFillShift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/OddClassBoundaryFill](OddClassBoundaryFill.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/TwoRowWidthOnset](TwoRowWidthOnset.md)

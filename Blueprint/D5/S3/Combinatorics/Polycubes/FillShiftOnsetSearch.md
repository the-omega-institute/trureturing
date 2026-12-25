# Finding the First Stable Four-Width Shift

## Abstract

Matching a block of four widths to the affine tail locates the first stable width.

**Theorem 1.1 (Exact search for the onset of a four-width shift).**

Lean statement: `D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch.rectangle_four_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch.rectangle_four_onset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a wall-free whole-block rectangle with reachable nearest distance D at least the bilateral axis count k. Take a nonempty inclusion cover by at most four feasible positive sets. Let F be the exact least full-target tick, a the difference F(5) minus F(1), and K the common cutoff 3kM+1, where M is the least common multiple of 1 through (k+1) factorial.

The known tail determines one reference value at each earlier width by moving forward a multiple of four and subtracting the gain for each step. The same gain is a lower bound for every four-width increment, so the reference is an upper bound. Once a width matches its reference, all later widths in that residue class match. Checking four consecutive widths therefore detects whether the recurrence holds from the first width onward.

Bisection returns the first stable positive width with at most the ceiling of the base-two logarithm of K block tests. Each block test compares up to four exact ticks with their references. The count leaves the cost of evaluating an exact tick as a separate input.

**Theorem 1.2 (The star-and-triple instance is stable from width one).**

Lean statement: `D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch.star_and_triple_onset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch.star_and_triple_onset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For left margins all one, right margins (3,2,2,2), and distance seven, the four-width gain is twenty-one at every positive width. The search with the exact asymmetric family tick formula therefore returns one.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch.rectangle_four_onset`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch.star_and_triple_onset`
- Dependency: [D5/S3/Combinatorics/Polycubes/ComplementaryFillShift](ComplementaryFillShift.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FamilyFillParity](FamilyFillParity.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowCommonWidthShift](FourRowCommonWidthShift.md)

# Multiples of four exclude a two-point gap

## Abstract

A cover with two exceptional membership patterns cannot attain a two-point real-to-grid score gap at a positive multiple of four.

**Theorem 1.1 (The real threshold at the grid optimum plus two is infeasible).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionFourMultiple.no_gap_at_four_multiple`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionFourMultiple.no_gap_at_four_multiple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite cover, a complete nonempty row order and two distinct occupied membership patterns. All other patterns change at most twice. At a positive radius divisible by four, if the grouped grid evaluator returns p, the grouped real evaluator cannot attain the threshold p plus two.

A gap at such a radius would occur at a least gap radius also divisible by four, since all gap radii are odd multiples of the first. If the real optimum there were divisible by four, halving the radius would give an even real optimum at a smaller radius, contradicting the characterization of the first radius. It suffices to exclude a gap with real score congruent to two modulo four.

At that score, use the half-grid witness and the necessity of all four exceptional-bit combinations on tight rows. The finite Farkas alternative supplies a probability weight on tight rows, balanced on all interior coordinates, with positive mass on a specified exceptional-bit relation. Otherwise a small feasible step with the boundary coordinates fixed would raise every tight row with that relation.

Representing row weights as consecutive cells of a unit interval pairs that positive-weight row with the cell half a unit away modulo one. Every balanced ordinary column occupies an interval of half the mass after orientation, so its signs cancel across the pair when the count is interior. Boundary counts have doubled coordinates divisible by four, so their contributions to the paired score vanish modulo eight. The exceptional doubled counts are odd, and the paired score is four modulo eight. This forces the exceptional signs within each row to have a relation determined by the two counts modulo four. Choosing the opposite relation for the positive-weight row gives the contradiction.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionFourMultiple.no_gap_at_four_multiple`
- Dependency: [D5/S3/Analytic/Convexity/FarkasAlternative](../../Analytic/Convexity/FarkasAlternative.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionGap](GroupedTwoExceptionGap.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusClass](GroupedTwoExceptionRadiusClass.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionTightRows](GroupedTwoExceptionTightRows.md)

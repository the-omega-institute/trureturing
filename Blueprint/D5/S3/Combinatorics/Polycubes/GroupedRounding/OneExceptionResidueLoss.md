# Score loss with one exceptional membership pattern

## Abstract

One exceptional membership pattern costs at most three score points under rounding, with a one-point bound when the offsets agree modulo four.

**Theorem 1.1 (Grid scores with one exceptional membership pattern).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionResidueLoss.single_exception_residue_loss`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionResidueLoss.single_exception_residue_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a complete nonempty row order and designate one occupied membership pattern. Every other occupied pattern changes at most twice. For every real score threshold feasible in the original count box, there is an attainable integer score threshold at most three points below it. The same grid choice is within one point when all row offsets are congruent modulo four.

Reflection about the root row makes the permitted columns intervals. The oriented offsets have the same parity. Subtract the root offset and decompose each difference into a multiple of four and a remainder in {0, 2}. Dropping the remainders loses at most two points. In the resulting score, the one-column slice rounding bound loses at most one further point. Restoring the original offsets cannot reduce the attained grid score. When the row offsets agree modulo four, all discarded remainders vanish.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionResidueLoss.single_exception_residue_loss`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedEvenExceptionalColumn](../GroupedEvenExceptionalColumn.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalGroupedScore](../IntervalGroupedScore.md)

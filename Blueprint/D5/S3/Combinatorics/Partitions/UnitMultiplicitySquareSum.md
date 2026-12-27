# The sum of the squares of positive multiplicities

## Abstract

Positive integer multiplicities are all one exactly when the sum of their squares is less than their total plus two, and this bound is sharp.

Let m be a finite list of positive integers. total(m) is the sum of its entries and squares(m) the sum of their squares. ones(m) says that all entries are one, which includes the empty list, and cons(2, m) is the list m with one more entry two.

The mathematics belongs to OmegaMath, and the theorem below applies its proofs.

**Theorem 1.1 (A sharp threshold for multiplicity one).**

$${(\forall m, \operatorname{ones}\left(m\right) \Leftrightarrow \operatorname{squares}\left(m\right) < \operatorname{total}\left(m\right) + 2)} \land {(\forall m, \operatorname{ones}\left(m\right) \Rightarrow \operatorname{squares}\left(\operatorname{cons}\left(2, m\right)\right) = \operatorname{total}\left(\operatorname{cons}\left(2, m\right)\right) + 2)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/UnitMultiplicitySquareSum.multiplicities_one_iff_square_sum_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The second clause shows that the number two cannot be replaced by a greater one.

These are Omega.SquareMultiplicity.all_one_iff_squares_lt and squares_of_one_double.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/UnitMultiplicitySquareSum.multiplicities_one_iff_square_sum_lt`

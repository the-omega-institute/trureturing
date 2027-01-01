# When a multinomial coefficient equals one

## Abstract

At most one occupied position characterizes unit multinomial coefficients.

For a finite list of natural numbers, the multinomial coefficient is the factorial of the sum divided by the product of the factorials. Positions are distinct: two equal positive entries contribute two nonzero positions. Empty lists and all-zero lists are included.

**Theorem 1.1 (The complete unit criterion).**

Lean statement: `D5/S3/Arith/Multinomial/UnitCriterion.multinomial_eq_one_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Multinomial/UnitCriterion.multinomial_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every list l of natural numbers, l.multinomial equals one if and only if the list obtained by removing zero entries has length at most one. There is no bound on the list length or its entries.

Induct on the list. Adding a head a multiplies the tail's coefficient by the binomial coefficient choosing a from a plus the tail sum. A product of natural numbers is one exactly when both factors are one. This binomial factor is one exactly when a is zero or the tail sum is zero. The zero-head case preserves the tail criterion. With a positive head, the tail sum vanishes exactly when its nonzero filter is empty; this leaves exactly one nonzero position. Conversely, at most one nonzero position forces these same factors to be one.

Taking l to be the decimal digits gives the criterion in OEIS A384955, revision 23, including n equal to zero. The universal list statement also permits entries above nine and arbitrary zero padding.

## References

- Truth anchor: `D5/S3/Arith/Multinomial/UnitCriterion.multinomial_eq_one_iff`

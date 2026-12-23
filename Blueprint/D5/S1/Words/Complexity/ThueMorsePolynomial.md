# Five distinct lifts after nine substitutions

## Abstract

A polynomial lower bound for the period-set complexity of the Thue-Morse word.

**Theorem 1.1 (A uniform lower bound at all lengths).**

Lean statement: `D5/S1/Words/Complexity/ThueMorsePolynomial.period_set_polynomial`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Complexity/ThueMorsePolynomial.period_set_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every length n greater than 512 to the power k, at least 5 to the power k distinct sets of proper positive periods occur among the length-n factors. The bound includes factors at every natural starting index.

Separate the factors by whether their endpoints agree. For unequal endpoints keep the count at n. For equal endpoints keep the larger count at n and n + 1. At a positive shift both endpoint types occur, which gives the base case.

Write n minus one as 512 times d plus a remainder. Expand a parent factor by nine substitutions and choose a start within its first block. Periods divisible by 512 recover the parent periods through d. If the chosen start carries the final letter into another block, the endpoint type determines the last possible parent period.

For each remainder and target type a finite certificate gives five starts for one fixed parent length and one fixed output length. For each pair of starts, a prefix and suffix comparison confined to their outer blocks distinguishes the resulting period sets. The certificates also check the endpoint bits and carries, so every induction step multiplies the count by at least five.

## References

- Truth anchor: `D5/S1/Words/Complexity/ThueMorsePolynomial.period_set_polynomial`
- Dependency: [D5/S1/Words/Complexity/ThueMorsePeriodSets](ThueMorsePeriodSets.md)
- Dependency: [D5/S1/Words/ThueMorseDyadic](../ThueMorseDyadic.md)

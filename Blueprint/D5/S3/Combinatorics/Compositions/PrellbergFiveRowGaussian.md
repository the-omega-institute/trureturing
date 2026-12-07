# First differences for five-row Gaussian polynomials

## Abstract

Centered interval decompositions of fixed-height Gaussian polynomials.

**Theorem 1.1 (Gaussian product with the denominator cleared).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_width_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_width_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For height b and width a, multiply the Gaussian polynomial by the product of qᶦ−1 for 1≤i≤b. The result is the product of qᵃ⁺ᶦ−1 over the same indices. The hook identity and symmetry of the rectangle give the induction step.

**Theorem 1.2 (Nonnegative first differences through the center).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_five_first_differences`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_five_first_differences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients of (1−q) times the Gaussian polynomial of a five-row rectangle of width a are nonnegative at ranks t with 2t≤5a. The proof uses the height-two, height-three, and height-five specializations of Zeilberger’s KOH identity as presented by Zanello, arXiv:1311.4480. Each recurrence is verified by clearing the Gaussian product denominators and checking a polynomial identity. Products of two centered intervals decompose into intervals with the summed center. The recurrences and their finite initial widths then give a decomposition into intervals centered at rank 5a/2.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_five_first_differences`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_width_product`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSevenPart](PrellbergSevenPart.md)

# First differences for five-row Gaussian polynomials

## Abstract

Centered interval decompositions of fixed-height Gaussian polynomials.

**Theorem 1.1 (Gaussian product with the denominator cleared).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_width_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_width_product` (`✓ std3`). ∎

*Citation.* Fabrizio Zanello (2014). *Zeilberger's KOH theorem and the strict unimodality of q-binomial coefficients*. DOI: [10.48550/arXiv.1311.4480](https://doi.org/10.48550/arXiv.1311.4480). URL: <https://arxiv.org/abs/1311.4480v2>.

*Commentary.*

For height b and width a, multiply the Gaussian polynomial by the product of qᶦ−1 for 1≤i≤b. The result is the product of qᵃ⁺ᶦ−1 over the same indices. Apply `D5/S3/Combinatorics/GaussianQuotient/OkadaPreMergedNonPalindromic.factorial_identity` at (a+b, b). Split the q-factorial at a and cancel the initial factor, whose constant coefficient is one. Reversing the sign of each of the b remaining factors on both sides gives the displayed product identity.

**Theorem 1.2 (Nonnegative first differences through the center).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_five_first_differences`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_five_first_differences` (`✓ std3`). ∎

*Citation.* Fabrizio Zanello (2014). *Zeilberger's KOH theorem and the strict unimodality of q-binomial coefficients*. DOI: [10.48550/arXiv.1311.4480](https://doi.org/10.48550/arXiv.1311.4480). URL: <https://arxiv.org/abs/1311.4480v2>.

*Commentary.*

The coefficients of (1−q) times the Gaussian polynomial of a five-row rectangle of width a are nonnegative at ranks t with 2t≤5a. The proof uses the height-two, height-three, and height-five specializations of Zeilberger’s KOH identity as presented by Zanello. Each recurrence is verified by clearing the Gaussian product denominators and checking a polynomial identity. Products of two centered intervals decompose into intervals with the summed center. The recurrences and their finite initial widths then give a decomposition into intervals centered at rank 5a/2.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_five_first_differences`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian.gauss_width_product`
- Truth anchor: `D5/S3/Combinatorics/GaussianQuotient/OkadaPreMergedNonPalindromic.factorial_identity`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSevenPart](PrellbergSevenPart.md)
- Dependency: [D5/S3/Combinatorics/GaussianQuotient/OkadaPreMergedNonPalindromic](../GaussianQuotient/OkadaPreMergedNonPalindromic.md)

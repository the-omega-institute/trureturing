# Positivity of the six-part quotient

## Abstract

First differences required for the corrected quotient of the six-part Gaussian census.

**Theorem 1.1 (Reduction to Gaussian first differences).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_positive_of_gaussian_first_differences`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_positive_of_gaussian_first_differences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write a=n−6. The polynomial obtained by extending each correction chain to length 4a+1 is symmetric in degree 5a. Its difference from the prescribed correction is a multiple of the six-term geometric sum with a nonnegative quotient. In the lower half, first differences of the extended correction occur exactly at multiples of three through a. Increasing the last cut gives a rank injection through a, and the cut (0,0,s,s,s) at rank 3s is outside its image. It therefore suffices to prove nonnegative Gaussian first differences at ranks t with a<t and 2t≤5a−5. Division by the six-term sum accumulates these differences in steps of six, and reflection supplies the upper half.

**Theorem 1.2 (Nonnegative integral residual quotient).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every total n at least nine with gcd(n,6)=3, subtract the divisor-three correction from the Gaussian census of the five cuts. The difference equals the six-term geometric sum times an integral polynomial with nonnegative coefficients. This is the six-part case of Prellberg's Theorem 2 in arXiv:2610.26878v1. The first differences of the five-row Gaussian polynomial meet the bound for the centered quotient, so this theorem supplies the input to the endpoint balance and its packet statistic.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_positive_of_gaussian_first_differences`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns](PrellbergSixPartRuns.md)

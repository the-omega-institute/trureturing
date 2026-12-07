# Positivity of the six-part quotient

## Abstract

First differences required for the corrected quotient of the six-part Gaussian census.

**Theorem 1.1 (Reduction to Gaussian first differences).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_positive_of_gaussian_first_differences`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_positive_of_gaussian_first_differences` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume n≥9 and gcd(n,6)=3, and write a=n−6. In the formal polynomial correction, replace the prescribed factor S(a+7,1) by the auxiliary factor S(4a+1,1). The auxiliary correction minus the original correction factors as the six-term geometric sum times a polynomial with nonnegative coefficients. The statistic uses the original n+1-vertex chains. In the lower half, first differences of the auxiliary correction occur exactly at multiples of three through a. Increasing the last cut gives a rank injection through a, and the cut (0,0,s,s,s) at rank 3s is outside its image. It therefore suffices to prove nonnegative Gaussian first differences at ranks t with a<t and 2t≤5a−5. Division by the six-term sum accumulates these differences in steps of six, and reflection supplies the upper half.

**Theorem 1.2 (Nonnegative integral residual quotient).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive` (`✓ std3`). ∎

*Citation.* Thomas Prellberg (2026). *A positivity conjecture of Prellberg and Stanton*. DOI: [10.48550/arXiv.2610.26878](https://doi.org/10.48550/arXiv.2610.26878). URL: <https://arxiv.org/abs/2610.26878v1>.

*Commentary.*

For every total n at least nine with gcd(n,6)=3, this is the m=6 restriction of the A,H construction in Prellberg's equation (2). Theorem 2 gives an integral quotient and coefficientwise nonnegativity because 6 is neither 2 nor n−2. The first differences of the five-row Gaussian polynomial meet the bound for the centered quotient, so this result supplies the input to the repository-derived endpoint balance and packet statistic.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_positive_of_gaussian_first_differences`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns](PrellbergSixPartRuns.md)

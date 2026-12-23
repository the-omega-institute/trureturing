---
bibkey: prellberg2026positivity
authors: Thomas Prellberg
year: 2026
title: "A positivity conjecture of Prellberg and Stanton"
doi: 10.48550/arXiv.2610.26878
url: https://arxiv.org/abs/2610.26878v1
claim: "Equation (2) defines the Gaussian terms Q_d, G, A and H, and Theorem 2 proves H in Z[q] with H in N[q] exactly when n is odd or m is outside {2,n-2}; equation (3) gives the polynomial quotient identity."
strata_touched:
  - D5/S3/Combinatorics/Compositions/PrellbergSixPart
  - D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection
  - D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns
  - D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Algebra/prellberg2026positivity -->
# Prellberg's positivity theorem for the restricted Gaussian quotient

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2610.26878
- URL: https://arxiv.org/abs/2610.26878v1
- Locator: Section 1, equation (2), for `Q_d`, `G`, `A` and `H`.
- Locator: Theorem 2, for `H in Z[q]` and the criterion
  `H in N[q] iff n is odd or m is not in {2,n-2}`.
- Locator: equation (3), for the decomposition of `R_(n,m)` from `A` and `H`.
- Locator: Section 5, Problem 2, which asks for a statistic on ordered positive
  compositions of `n` into `m` parts whose generating polynomial is `R_(n,m)`.

## Applicability

The repository uses the source parameters `m = 6`, `n >= 9` and
`gcd(n,6) = 3`. In this restriction, the source's correction `A` is the
divisor-three term `Q_3 = [n/3 - 1 choose 1]_(q^3)`, and `H` is the
residual quotient after division by the six-term geometric sum.
Because `6` is neither `2` nor `n-2`, Theorem 2 supplies the integral and
coefficientwise nonnegative conclusions recorded by
`residual_divisibility` and `residual_quotient_positive`. The packet
construction and the composition statistic are repository-derived.
`correctionPartition` implements the divisor-three contribution in equation (2),
and `composition_identity` realizes Problem 2 of Section 5 on the stated
six-part domain.

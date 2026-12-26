---
bibkey: wisniewska2025weierstrass
authors: Halina Wiśniewska
year: 2025
title: "Weierstrass functions and a generalization of the additive-multiplicative Weierstrass inequality"
doi: 10.48550/arXiv.2512.04650
url: https://arxiv.org/abs/2512.04650
claim: "The classical Weierstrass product inequality says that the product of numbers in the interval from 0 to 1 is at least their sum minus their number plus one."
strata_touched:
  - D5/S3/LinearAlgebra/OrderFreeInnovations/InnovationSum
license: citation-only
triage: anchor
---

# The Weierstrass product inequality

## Verified locator

[DOI:10.48550/arXiv.2512.04650](https://doi.org/10.48550/arXiv.2512.04650),
[arXiv:2512.04650](https://arxiv.org/abs/2512.04650), version 1.

- Section 1, inequality (2), states the classical inequality: the product of the numbers `1 - a_i` is at least one
  minus the sum of the `a_i`, for `a_i` between 0 and 1. It refers to p. 210 of D. S. Mitrinović, Analytic
  Inequalities, for this form.
- Section 1, inequality (3), is the equivalent form for `x_i = 1 - a_i`: the product of the `x_i` is at least the sum
  of the `x_i` minus `n - 1`.

The cited section states the inequality without the case of equality. The second inequality of the Lean theorem is the
classical inequality between the arithmetic and the geometric mean, written without roots.

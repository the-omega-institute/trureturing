---
bibkey: ortega1968newton
authors: J. M. Ortega
year: 1968
title: The Newton-Kantorovich Theorem
doi: 10.2307/2313800
url: https://www.jstor.org/stable/2313800
claim: A Lipschitz derivative and bounds on the initial inverse derivative and Newton step give a semilocal convergence theorem via a scalar quadratic majorant.
strata_touched:
  - D5/S3/Analytic/PowerSeries/DottieNewton
license: citation-only
triage: anchor
---

<!-- GID: D5/L/AnalyticClosure/ortega1968newton -->
# Newton convergence by a quadratic majorant

## Verified locator

Ortega's article appears in The American Mathematical Monthly 75(6),
pp. 658–660, DOI 10.2307/2313800. [JSTOR record](https://www.jstor.org/stable/2313800)

In the separately hosted article scan, the theorem on printed p. 658 uses
a Lipschitz bound K for the derivative, a bound β for the inverse derivative
at the initial point, and a bound η for the size of the first Newton step.
The sufficient inequality is βKη ≤ 1/2 with the indicated closed ball
in the domain. Lemma 3 on p. 659
compares the Newton sequence with a scalar quadratic majorant in equation (6).
The proof concludes on p. 660.
[Theorem, p. 658](https://jasoncantarella.com/downloads/2313800.pdf#page=2) ·
[Lemma 3, p. 659](https://jasoncantarella.com/downloads/2313800.pdf#page=3) ·
[Proof conclusion, p. 660](https://jasoncantarella.com/downloads/2313800.pdf#page=4)

## Comparison at the zero seed

For F(x) = x − cos x at the seed 0, the inverse derivative and the first
step both have magnitude one. A Lipschitz bound on F′ on an open interval
about 0 is at least one because F″(0) = 1. Thus Ortega's sufficient
inequality fails at this seed. The segment integral specific to this
residual proves convergence from 0 and every other seed in [0, 1], and
supplies the sharp quadratic coefficients on the two stated intervals.

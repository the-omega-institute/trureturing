---
bibkey: salov2012dottie
authors: Valerii Salov
year: 2012
title: Inevitable Dottie Number. Iterals of cosine and sine
doi: 10.48550/arXiv.1212.1027
url: https://arxiv.org/abs/1212.1027v1
claim: Repeated real cosine has its second image in [cos 1, 1], and the subsequent nested bounds approach the Dottie number.
strata_touched:
  - D5/S3/Analytic/PowerSeries/DottieNewton
license: citation-only
triage: anchor
---

<!-- GID: D5/L/AnalyticClosure/salov2012dottie -->
# Cosine iteration and the Dottie fixed point

## Verified locator

Salov's arXiv v1 record (DOI 10.48550/arXiv.1212.1027) gives the abstract
for convergence of real cosine iterates to the unique fixed point.
[arXiv v1](https://arxiv.org/abs/1212.1027v1)

In §2, printed p. 3 gives the first two real cosine image intervals and
begins the chain-rule calculation for derivatives of iterates. Printed
pp. 5–6 give the nested endpoint bounds and their convergence to the
fixed point. [PDF p. 3](https://arxiv.org/pdf/1212.1027v1#page=3) ·
[PDF pp. 5–6](https://arxiv.org/pdf/1212.1027v1#page=5)

## Correspondence with the cosine fixed point

The frozen theorem `DottieIteration.cos_iterate_tendsto` supplies the unique
real cosine fixed point in (0, 1), together with the convergence of repeated
cosine. The Newton proof uses the fixed-point identification. Its orbit
composes the map x − (x − cos x)/(1 + sin x), given under “Second question”
in §24.5. The book gives the leading quadratic coefficient and illustrates
the orbit starting at 1. The exact weighted factor on [0, 1], its strict order
and the resulting optimal endpoint bounds are derived in `DottieNewton`.
[Quantum Geometry §24.5](https://github.com/the-omega-institute/trureturing-books/blob/dd448829fced1c90556ca5e85e32eafdc2c56b05/books/quantum-geometry/en/ch24-s05-convergence-and-acceleration.md#L46-L58) ·
[Newton example starting at 1](https://github.com/the-omega-institute/trureturing-books/blob/dd448829fced1c90556ca5e85e32eafdc2c56b05/books/quantum-geometry/en/ch24-s05-convergence-and-acceleration.md#L105-L113)

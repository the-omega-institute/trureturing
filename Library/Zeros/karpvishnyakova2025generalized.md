---
bibkey: karpvishnyakova2025generalized
authors: Dmitrii Karp; Anna Vishnyakova
year: 2025
title: Generalized f-Eulerian polynomials
doi: 10.48550/arXiv.2509.13897
url: https://arxiv.org/html/2509.13897v1
claim: Section 2.1 Open Problem 2 asks whether strictly negative real zeros of the Pochhammer-weighted generating numerators are preserved under polynomial multiplication.
strata_touched:
  - D5/S3/Zeros/PochhammerDeformation/Numerator
  - D5/S3/Zeros/PochhammerDeformation/TwoFactor
license: citation-only
triage: anchor
---

# Generalized f-Eulerian polynomials

The v1 source uses a positive real parameter a and the coefficient f(n)(a)_n/n!.
For a nonzero polynomial f the numerator W is defined by the generating
series W(x)/(1-x)^(a+deg f). For f*g the exponent is a+deg f+deg g and the
coefficient is f(n)g(n)(a)_n/n!. The product uses a single rising weight.

The exact formal-series correspondence is Numerator.numerator_series and
Numerator.numerator_unique. The endpoint Numerator.openProblem2 takes
arbitrary numerator witnesses for all three source identities. Strict
negativity is equivalent to the closed Newton interval condition together
with W(0) being nonzero. The transport covers degree drops because the Newton
endpoint -1 has no finite inverse image. The value W(1) is nonzero for nonzero f.
The numerator at zero equals f(0).

Vishnyakova's arXiv:2608.03723v1, Definition 1.4, defines the same operator
on the normalized falling basis. Its Open Problem 1.9 asks about the
closed interval [-1,0] for both transformed factors; TwoFactor.lOp_mul_preserves_unit_interval
proves the unrestricted two-factor property for nonzero real polynomials.
The two endpoints together include nonzero constants and degree drops.
Thirteen supporting registrations are pending under [#42410](https://github.com/the-omega-institute/trureturing/issues/42410).

The formalization settles the v1 statements. Literature priority beyond
the inspected versions remains unverified. Wagner's classical a=1 case
is a relevant antecedent (1992, DOI 10.1016/0022-247X(92)90261-B).

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2509.13897
- Version inspected: https://arxiv.org/html/2509.13897v1
- https://arxiv.org/html/2509.13897v1#Thmopenproblem2
- https://arxiv.org/html/2608.03723v1#S1.count4
- https://arxiv.org/html/2608.03723v1#S1.count9

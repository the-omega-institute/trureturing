---
bibkey: petojevictamura2026collatzprimes
authors: Aleksandar Petojević; Shunya Tamura
year: 2026
title: "Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps"
doi: 10.48550/arXiv.2611.39424
url: https://arxiv.org/abs/2611.39424v1
claim: "Theorem 12.53 gives uniform agreement of the prime and integer fractions for shortcut-Collatz invariant sets with bounded finite defect, using classical RH. Problem 14.4 asks for the same limit without that premise."
strata_touched: []
license: citation-only
triage: anchor
---

# Prime density for finite-defect Collatz invariance

## Verified locator

The preprint DOI [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424)
identifies the arXiv record. The declared URL <https://arxiv.org/abs/2611.39424v1>
pins arXiv:2611.39424v1 (29 November 2026).

The comparison in Theorem 12.53 and Problem 14.4 fixes a nonnegative cutoff.
For each real input, it takes the supremum of the absolute difference between
the prime fraction and the integer count divided by the real input. The
supremum runs over all sets of positive integers whose finite symmetric
difference with their inverse image under the shortcut map has maximum at
most the cutoff. The maximum of the empty defect is zero.
[Definition 5.1](https://arxiv.org/html/2611.39424v1#S5.Thmtheorem1) ·
[Theorem 12.53](https://arxiv.org/html/2611.39424v1#S12.Thmtheorem53) ·
[Problem 14.4](https://arxiv.org/html/2611.39424v1#S14.Thmtheorem4)

The paper uses classical RH to place the nontrivial zeros on the critical
line in the Selberg short-interval estimate. In the repository, the frozen
`riemannHypothesis : RiemannHypothesis` in `D5.S3.Zeros.GRH` supplies that
step. The quantitative coalescence argument uses the signed relation chain
and transfers surviving path mass to the exceptional fraction of a dyadic
period. [Relation chain](https://arxiv.org/html/2611.39424v1#S11) ·
[Uniform coalescence](https://arxiv.org/html/2611.39424v1#S12) ·
[Frozen RH theorem](https://github.com/the-omega-institute/trureturing/blob/541e140e57f79248dad7adf9ab6a91d67d921ee2/D5/S3/Zeros/GRH.lean#L18)

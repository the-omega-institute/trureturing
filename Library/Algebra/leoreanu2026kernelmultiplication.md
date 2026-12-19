---
bibkey: leoreanu2026kernelmultiplication
authors: Violeta Leoreanu-Fotea and Amor Hasić
year: 2026
title: "Kernel Multiplication Modules"
doi: 10.48550/arXiv.2612.19297
url: https://arxiv.org/abs/2612.19297v1
claim: "Section 11, Problem 1 asks when the kernel multiplication property passes to localization without finite presentation."
strata_touched:
  - D5/S3/Algebra/KernelMultiplicationRank
  - D5/S3/Algebra/KernelMultiplicationLocalization
license: citation-only
triage: anchor
---

## Verified locator

DOI: 10.48550/arXiv.2612.19297

Source: https://arxiv.org/abs/2612.19297v1

[Versioned PDF](https://arxiv.org/pdf/2612.19297v1), §11, Problem 1, p. 14.

> Under what conditions does the KM property pass to localizations without finite presentation? Theorem 6.1 does not settle this case.

Definition 2.1 (p. 2) quantifies over every endomorphism of a unital module over a commutative ring with identity and requires an ideal whose product with the module equals the kernel. Theorem 6.1 (p. 7) assumes a finitely presented KM module and an arbitrary multiplicative set. Its proof uses localization of the endomorphism ring and exactness of localization. Corollary 5.6 (p. 6) identifies KM vector spaces over a field as precisely those of dimension at most one.

## Mathematical scope

The mixed-prime module with first, second and difference denominator supports respectively {2,5}, {3,5} and {2,3} gives a failure of unconditional ascent. Its endomorphisms act by a single rational scalar, but localization at powers of 30 is the free plane over the ring of rationals with denominators supported on {2,3,5}. The coordinate projection obstructs KM there. Over integral domains the torsion-free case admits a criterion for KM at every localization avoiding zero: the fraction-field rank is at most one.

The related split kernel multiplication terminology in arXiv:2611.12320v1 concerns decompositions of submodules. It is a separate property; Definition 2.1 here concerns kernels themselves. The supplied literature screen and searches of the pinned repository and Mathlib did not identify a formal result matching these two conclusions. The prime-divisibility approach is related to classical rigidity of torsion-free abelian groups. Exhaustive external priority is unverified.

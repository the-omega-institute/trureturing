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

Definition 2.1 (p. 2) quantifies over every endomorphism of a unital module over a commutative ring with identity and requires an ideal whose product with the module equals the kernel. Theorem 6.1 (p. 7) assumes a finitely presented KM module and an arbitrary multiplicative set. Its proof uses localization of the endomorphism ring and exactness of localization. Proposition 4.6 (pp. 4–5) already proves that every nonzero torsion-free rank-one module over an integral domain is KM and Rickart: a nonzero endomorphism extends to a nonzero endomorphism of the one-dimensional fraction-field space and is therefore injective. Corollary 5.6 (p. 6) identifies KM vector spaces over a field as precisely those of dimension at most one.

## Mathematical scope

The mixed-prime module with first, second and difference denominator supports respectively {2,5}, {3,5} and {2,3} gives a failure of unconditional ascent. Its endomorphisms act by a single rational scalar, but localization at powers of 30 is the free plane over the ring of rationals with denominators supported on {2,3,5}. The coordinate projection obstructs KM there. For torsion-free modules over integral domains, the compiled all-localizations equivalence derives the criterion of fraction-field rank at most one from the ingredients in Proposition 4.6 and Corollary 5.6, preservation of rank and torsion-freeness under localization away from zero, and the trivial zero-module case. The implemented sufficiency proof directly constructs an independent pair from a nonzero image and a nonzero kernel, which rank at most one excludes. The compiled conclusion concerns KM.

The related split kernel multiplication terminology in arXiv:2611.12320v1 concerns decompositions of submodules. It is a separate property; Definition 2.1 here concerns kernels themselves. The literature screen and bounded searches of the pinned repository and Mathlib identified no existing Lean declaration covering either full formal statement. Proposition 4.6 and Corollary 5.6 supply the mathematical ingredients of the scoped rank criterion. The prime-divisibility approach is related to classical rigidity of torsion-free abelian groups. Exhaustive external priority is unverified.

---
bibkey: marashdeh2026typebound
authors: Mohammad F. Marashdeh
year: 2026
title: "An upper bound for the type of a numerical semigroup, and a reduction of Wilf’s conjecture"
doi: 10.48550/arXiv.2608.12531
url: https://arxiv.org/abs/2608.12531v1
claim: "Conjecture 4.9 asks whether the type is at most the embedding dimension minus one plus the sum of right-member counts over the pseudo-Frobenius numbers."
strata_touched:
  - D5/S3/Arith/NumericalSemigroups/Marashdeh/Result
license: citation-only
triage: anchor
---

# Marashdeh on the type and right-member counts

## Verified locator

[arXiv v1](https://arxiv.org/abs/2608.12531v1) · [DOI](https://doi.org/10.48550/arXiv.2608.12531)

- Section 1 gives the numerical-semigroup data, including the multiplicity, conductor, type, embedding dimension, and pseudo-Frobenius numbers. [Section 1](https://arxiv.org/html/2608.12531v1#S1)
- Lemma 2.1 relates pseudo-Frobenius numbers to maximal Apéry elements and gives the Apéry residue and upper-bound properties. At the multiplicity, Lemma 4.1 identifies the minimal positive Apéry elements in the semigroup order with the primitive elements other than the multiplicity and the maximal Apéry elements with the pseudo-Frobenius numbers shifted by the multiplicity. Conjecture 4.9 asks for the inequality on every proper numerical semigroup. Here the contribution of a pseudo-Frobenius number f counts the semigroup members in (f,F], where F is the Frobenius number. [Lemma 2.1](https://arxiv.org/html/2608.12531v1#S2.Thmtheorem1) · [Lemma 4.1](https://arxiv.org/html/2608.12531v1#S4.Thmtheorem1) · [Conjecture 4.9](https://arxiv.org/html/2608.12531v1#S4.Thmtheorem9)
- Section 7 uses the bound c ≤ 2m for a Wilf equality statement. Section 8 reports a genus-35 verification of Conjecture 4.9. [Section 7](https://arxiv.org/html/2608.12531v1#S7) · [Section 8](https://arxiv.org/html/2608.12531v1#S8)

The formal proof partitions the pseudo-Frobenius numbers at the last semigroup member below the conductor and derives the terminal-run incidence identity in `Reduction.lean`. The formal theorem covers all multiplicities with c ≤ 3m. The public research issue records the earlier c ≤ 2m argument and the revised mixed charge for the extension. The universal assertion on c > 3m remains open. [Prospective scope](https://github.com/the-omega-institute/trureturing/issues/39647) · [Revised charge](https://github.com/the-omega-institute/trureturing/issues/39647#issuecomment-7405589658)

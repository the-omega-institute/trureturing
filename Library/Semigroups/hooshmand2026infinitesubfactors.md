---
bibkey: hooshmand2026infinitesubfactors
authors: Mohammad Hadi Hooshmand
year: 2026
title: Subindices and subfactors of infinite groups and numbers
doi: 10.48550/arXiv.2604.08724
url: https://arxiv.org/abs/2604.08724v1
claim: Problem 2.14(b) asks whether one subset of an infinite group can admit both finite and infinite maximal right subfactor algorithm runs.
strata_touched:
  - D5/S3/Arith/Additive/HooshmandProblem214b
license: citation-only
triage: anchor
---

# Mixed lengths in the right subfactor algorithm

## Verified locator

Versioned source: https://arxiv.org/abs/2604.08724v1

Full paper: https://arxiv.org/pdf/2604.08724v1

- [§2.2 The RSFA algorithm for infinite groups / §2.2 无限群的右子因子算法](https://arxiv.org/html/2604.08724v1#S2.SS2)
- [Problem 2.14(b) / 问题 2.14(b)](https://arxiv.org/html/2604.08724v1#S2.I8.i2)

DOI: https://doi.org/10.48550/arXiv.2604.08724

The paper credits M. H. Hooshmand. The arXiv v1 metadata lists Mohammad Hadi
Hooshmand.

## Right subfactor algorithm

Section 2.2 defines the right subfactor algorithm (RSFA). Fix a nonempty subset
\(A\) of a group \(G\). The first choice \(g_0\) is arbitrary. Each later
choice avoids every earlier right translate \((A^{-1}A)g_i\). A finite run
stops at the least index \(N\) for which these translates cover \(G\), so it
makes \(N+1\) choices. An infinite run is maximal if the union of all its
translates covers \(G\).

Lemma 2.9 identifies the countable right subfactors with the images of
maximal runs. Theorem 2.12(a–b) identifies the valid finite prefixes with
direct products by \(A\) and relates the cover criterion to right-subfactor
maximality. Problem 2.14(b) asks for both finite and infinite behavior for a
single subset, including the case where the infinite run is maximal.

---
bibkey: chenvanderholstwang2026highchromatic
authors: Guantao Chen, Hein van der Holst, and Shengze Wang
year: 2026
title: High-chromatic tournament parts without a complete pair of cyclic triangles
doi: 10.48550/arXiv.2610.37920
url: https://arxiv.org/abs/2610.37920v1
claim: "Lemma 3.4 states that for N ≥ 2, every odd labelling of nonzero N-coordinate sign vectors by ±1 through ±(N − 1) gives opposite labels to two vectors comparable under extension of assigned signs."
strata_touched:
  - D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker
license: citation-only
triage: anchor
---

# The octahedral Tucker lemma for finite signed words

## Verified locator

The arXiv v1 record gives 27 October 2026 as the submission date and lists the arXiv-issued DataCite DOI 10.48550/arXiv.2610.37920. [Version 1 record](https://arxiv.org/abs/2610.37920v1)

Section 3.2, “A combinatorial proof using Tucker’s lemma,” defines the sign-vector order and states Lemma 3.4, “Octahedral Tucker lemma,” on printed and PDF page 9. The section credits A. W. Tucker’s classical lemma in reference [11] and cites Matoušek [6] and Ziegler [12] for the octahedral form. [Version 1, page 9](https://arxiv.org/pdf/2610.37920v1#page=9)

## Formal correspondence

For $N \ge 2$, the source uses nonzero vectors in $\{-1,0,1\}^N$ and writes $\sigma \preceq \tau$ when $\tau_i = \sigma_i$ at every nonzero coordinate of $\sigma$. An odd labelling $\lambda$ has values in $\{\pm 1,\ldots,\pm(N-1)\}$ and satisfies $\lambda(-\sigma)=-\lambda(\sigma)$. The lemma gives $\sigma \preceq \tau$ with $\lambda(\sigma)=-\lambda(\tau)$.

In `OctahedralTucker.exists_complementary_pair`, take $d=N$. A Lean vertex lists exactly the nonzero coordinates with their signs. Signed-set inclusion is the source’s extension order, and `antipode` negates all assigned signs. The label $(i,b)$ in `Fin (d - 1) × Bool` has magnitude $i+1$ and is positive when $b$ is true, so `opposite` is integer negation under this encoding. The Lean statement also covers $d=1$ vacuously because its vertex set is inhabited and its label set is empty.

The citation attests the classical statement. The Lean development supplies the finite hemisphere incidence parity proof.

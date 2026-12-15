---
bibkey: khamsehomidi2012generalization
authors: Amir Khamseh and Gholamreza Omidi
year: 2012
title: A generalization of Ramsey theory for stars and one matching
doi: 10.48550/arXiv.1203.2339
url: https://arxiv.org/pdf/1203.2339v1#page=4
claim: "Theorem 2.5 gives the exact one-omission Ramsey number for stars under its size condition. With three colors and a common odd leaf count 2m+1, the threshold is 3m+2."
strata_touched:
  - D5/S3/Combinatorics/Graph/DoubleStars/OneOmissionStar
license: citation-only
triage: anchor
---

# A generalization of Ramsey theory for stars and one matching

## Verified locator

[DOI](https://doi.org/10.48550/arXiv.1203.2339)

Section 1 defines $r^t_{t-1}(G_1,\ldots,G_t)$ as the least order at which
every edge coloring of the complete graph with $t$ colors contains a
copy of some $G_i$ missing color $i$. With every $G_i$ the same star,
this asks for an ordinary copy omitting any one color. Section 1 credits
Chung–Chung–Liu [2] for the earlier $t=3$ star result. Khamseh–Safareh
give the same attribution in their introduction.
[Khamseh–Omidi, Section 1](https://arxiv.org/pdf/1203.2339v1#page=2) ·
[Khamseh–Safareh, Section 1](https://arxiv.org/html/2612.18292v1#S1.p3.1)

Theorem 2.5 uses $\Sigma=\sum_i(k_i-1)$ and
$x=\lfloor(\Sigma+t-1)/(t-1)\rfloor$. It assumes the largest leaf count
$k_t\le R_{t-1}-1$, where $R_{t-1}$ is the one-omission Ramsey number for
the first $t-1$ stars. The answer is $x+1$ except when $x$ is odd,
$\Sigma$ has remainder zero modulo $t-1$, and some $k_i$ is even.
[Theorem 2.5, arXiv version 1, p. 4](https://arxiv.org/pdf/1203.2339v1#page=4)

Take $t=3$ and $k_1=k_2=k_3=k=2m+1$. For $m\ge1$, the two-color
monochromatic star threshold is $R_2=2k$ by the odd-leaf case of
Burr–Roberts, recalled after Theorem 2.5. This gives $k\le R_2-1$.
Here $\Sigma=6m$, $x=3m+1$, and all three leaf counts are odd, so the
answer is $x+1=3m+2$. When $m=0$, a single edge omits a color and
complete graphs of order below two contain no edge, giving the same
formula. [Two-color formula, p. 5](https://arxiv.org/pdf/1203.2339v1#page=5)

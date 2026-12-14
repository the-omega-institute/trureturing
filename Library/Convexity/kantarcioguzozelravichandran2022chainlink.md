---
bibkey: kantarcioguzozelravichandran2022chainlink
authors: Ezgi Kantarcı Oğuz, Cem Yalım Özel, Mohan Ravichandran
year: 2022
title: Chainlink Polytopes and Ehrhart-Equivalence
doi: 10.48550/arXiv.2211.08382
url: https://arxiv.org/abs/2211.08382v1
claim: Definition 3.1 gives cyclic box and link inequalities. The paragraph after Lemma 6.1 asks when their feasible set is nonempty and gives a necessary average bound.
strata_touched:
  - D5/S3/Geometry/Convex/ChainlinkCriterion
license: citation-only
triage: anchor
---

## Verified locator

The arXiv DOI identifies the preprint. The versioned abstract record selects v1, submitted 15 November 2022, for the page references below. [DOI 10.48550/arXiv.2211.08382](https://doi.org/10.48550/arXiv.2211.08382) · [arXiv v1](https://arxiv.org/abs/2211.08382v1)

Definition 3.1 on printed p. 6 defines $\mathrm{CL}(a,\ell)$ for a composition $a=(a_1,\ldots,a_s)$ of $n$ and $\ell\ge0$. It imposes $0\le x_i\le a_i$ and $x_i-x_{i+1}\le a_i-\ell$ with cyclic indices. The paragraph after Lemma 6.1 on printed p. 16 asks when this polytope is nonempty and gives the necessary bound $s\ell\le\sum_i a_i$. The question concerns the full polytope. Definition 3.1 also defines its total-sum slices. [Definition 3.1](https://arxiv.org/pdf/2211.08382v1#page=6) · [Nonemptiness question](https://arxiv.org/pdf/2211.08382v1#page=16)

The conference version, *Chainlink Polytopes*, Sém. Lothar. Combin. 89B (2023), Art. 67, poses the same question in §5, printed p. 10, after Lemma 5.1. The journal version, *Chainlink Polytopes and Ehrhart Equivalence*, appeared in *Annals of Combinatorics* 28 (2024), 1141–1166. [Journal DOI](https://doi.org/10.1007/s00026-023-00683-x)

## Mathematical precedents

Classical difference constraints characterize feasibility by the absence of negative cycles. Set $y_i=-x_i$ and add an auxiliary vertex $o$ with $y_o=0$. In the convention that an edge $u\to v$ of weight $w$ means $y_v-y_u\le w$, use the edges $i\to i+1$ of weight $a_i-\ell$, $o\to i$ of weight zero, and $i\to o$ of weight $a_i$. The ring yields the full-cycle inequality. A simple cycle through $o$ and a path of $k$ ring edges ending at $i$ gives the block inequality $k\ell\le\sum_{r=0}^k a_{i-r}$. Shortest distances from $o$ are the greatest feasible $y$ coordinates, since every path gives an upper bound on $y_i$. Their negatives give the least feasible $x$ coordinates. [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*, 3rd ed., §24.4](https://mitpress.mit.edu/9780262033848/introduction-to-algorithms/)

Lindley’s single-server recursion has the form $W_{i+1}=\max(0,W_i+\ell-a_i)$ with these increments. Unrolling from zero gives maxima of backward partial sums. With periodic increments and nonpositive total increment per period, removing whole periods from a backward sum can only increase its weight, so lengths $0\le k<s$ suffice. This gives a periodic least solution. Imposing the coordinate caps $W_i\le a_i$ recovers the block bounds. The explicit capped cyclic criterion and least-point formula are this specialization. [Lindley, “The Theory of Queues with a Single Server”](https://doi.org/10.1017/S0305004100027638)

## Priority scope

The bounded literature screen located the question in the preprint and conference versions and found no matching explicit formula in arXiv:2206.05517v3, 2508.04396v4, or 2606.21923v2. Priority for the explicit formulas remains unverified because coverage excludes the full journal text and a comprehensive forward-citation search. [Citing version 2206.05517v3](https://arxiv.org/abs/2206.05517v3) · [Citing version 2508.04396v4](https://arxiv.org/abs/2508.04396v4) · [Citing version 2606.21923v2](https://arxiv.org/abs/2606.21923v2) · [Problem dossier](../../Problems/kantarci-oguz-ozel-ravichandran-2022-chainlink-nonemptiness.md)

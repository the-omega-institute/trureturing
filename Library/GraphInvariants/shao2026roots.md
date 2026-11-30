---
bibkey: shao2026roots
authors: Pingping Shao; Chengye Zhao
year: 2026
title: On the Roots of Connected Domination Polynomials
doi: 10.48550/arXiv.2609.06569
url: https://arxiv.org/abs/2609.06569v5
claim: "Definitions 1.1–1.3 define domination, connected domination and the ordinary domination polynomial. Section 1.1 gives the connected domination polynomial on actual vertex sets. Open Problem 4 asks whether genuine limit curves arise from natural families of connected domination roots."
strata_touched: []
license: citation-only
triage: anchor
---

# On the Roots of Connected Domination Polynomials

## Verified locator

DOI: 10.48550/arXiv.2609.06569

Source: https://arxiv.org/abs/2609.06569v5

Definitions 1.1 and 1.2 require a connected dominating set $S$ to dominate
every vertex outside $S$ and to induce a connected subgraph of $G$. In §1.1,
following the ordinary domination polynomial of Definition 1.3, $d_c(G,k)$
counts such subsets of cardinality $k$, so $D_c(G,z)=\sum_k d_c(G,k)z^k$ for
a connected graph. [Definitions and polynomial](https://arxiv.org/html/2609.06569v5#S1.SS1)

Section 5.2, Open Problem 4, asks

> whether genuine limit curves, in the sense of the $K_{n,n}$ analysis of [8], can arise from natural families of connected domination roots

The reference [8] is Brown and Tufts, *On the roots of domination polynomials*,
*Graphs and Combinatorics* 30 (2014), 527–547. Their $K_{n,n}$ analysis concerns
ordinary domination roots. Open Problem 4 also asks about root bounds and
coefficient shape. [Open Problem 4](https://arxiv.org/html/2609.06569v5#S5.SS2.SSS0.Px4) ·
[Brown–Tufts](https://doi.org/10.1007/s00373-013-1306-z)

Lemma 4.1 obtains density on $|1+z|=1$ by starting with the zero root
of a connected domination polynomial and substituting $(1+z)^n-1$ via
Theorem 2.1. [Lemma 4.1](https://arxiv.org/html/2609.06569v5#S4.Thmtheorem1)

## Related connected domination results

Markus Dod, *Domination in graphs with application to network reliability*
(2015), ch. 6, Theorem 6.42, gives
$D_c(K_{m,n},z)=((1+z)^m-1)((1+z)^n-1)$ for the range $m,n\ge2$ used here.
In that range a connected dominating subset meets both parts. Meeting both
parts suffices for domination and induced connectivity, and a subset entirely
in one part either has at least two vertices with no edges or is a singleton
that misses another vertex in the same part. For $m=n\to\infty$ the roots
$-1+e^{2\pi i k/n}$ have limit set $|1+z|=1$ by the density of equally spaced
angles as the mesh tends to zero. [Dod, Theorem 6.42](https://d-nb.info/1220912212/34)

Definition 6.56 and Lemma 6.57 give the connected domination reliability
change of variables $D\mathrm{Rel}_c(G,p)=(1-p)^{|V(G)|}D_c(G,p/(1-p))$
for $p\ne1$, with the polynomial value at $p=1$ supplied by the defining
sum. For these complete bipartite graphs the circle in the reliability
coordinate is $|1-p|=1$, since $1+z=1/(1-p)$.
[Dod, §6.4](https://d-nb.info/1220912212/34)

The pendant length-three theta family has the equimodular locus
$|1+z|^2=|1+2z|$ and the isolated point $-1$ as its finite root-limit set.
The problem dossier exhibits an arc on this locus that lies on no circle.
Literature coverage is bounded to the cited sources and the search scope
recorded in the issue. [Problem dossier](../../Problems/shao-zhao-connected-domination-limit-curve.md) ·
[#36573](https://github.com/the-omega-institute/trureturing/issues/36573)

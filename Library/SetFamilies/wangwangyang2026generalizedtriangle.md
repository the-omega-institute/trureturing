---
bibkey: wangwangyang2026generalizedtriangle
authors: Jian Wang, Wenbin Wang, Weihua Yang
year: 2026
title: Hypergraph Turán problem of the generalized triangle with bounded matching number
doi: 10.37236/14444
url: https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18
claim: "Conjecture 23 bounds the total number of edge copies in a two-colored F5-free family of 3-uniform hypergraphs."
strata_touched:
  - D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation
license: citation-only
triage: anchor
---

# Wang, Wang, and Yang on two-colored generalized triangles

## Verified locator

DOI: 10.37236/14444

URL: https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18

*The Electronic Journal of Combinatorics* **33**(4) (2026), #P4.18.
Page 1 defines the generalized triangle $F_5$. Section 5, page 22, defines a
two-colored copy immediately before Conjecture 23. The corresponding statement
in arXiv v2 is Conjecture 5.2. [Journal](https://doi.org/10.37236/14444) ·
[arXiv v2, §5](https://arxiv.org/html/2507.04579v2#S5.Thmthm2)

## Copy and counting conventions

The pattern has vertices $a,b,c,d,e$ and edges $abc,abd,cde$. A copy uses
five distinct vertices. In the edge-colored multi-3-graph
$\mathcal H_1+\cdots+\mathcal H_p$, each layer contributes one copy of each of
its edges, with color equal to the layer index. The three chosen edge copies
of a two-colored $F_5$ use exactly two distinct layer indices. Different layers
may contain the same triple.

Conjecture 23 takes a positive vertex count $n$, assumes $p\ge 2$, and requires
the absence of a two-colored $F_5$. Its bound on the total of the layer sizes is

$$
\sum_{i=1}^p |\mathcal H_i|
\le \max\!\left\lbrace\binom n3,\,
p\left\lfloor\frac n3\right\rfloor
 \left\lfloor\frac{n+1}3\right\rfloor
 \left\lfloor\frac{n+2}3\right\rfloor\right\rbrace.
$$

The preceding Conjecture 22 concerns the matching-constrained Turán number and
states its own lower bound on $n$.

---
bibkey: cicerone2026faultvisibility
authors: Serafino Cicerone
year: 2026
title: "Co-degree conditions for fault-tolerant mutual-visibility problems in graphs of diameter two"
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
claim: The mutual and outer fault-tolerant visibility definitions, reported Kneser values, and the remaining range in Problem 1.
strata_touched:
  - D5/S3/Combinatorics/Graph/Kneser/CiceroneHighFaultMutualCounting
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual
  - D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter
license: citation-only
triage: anchor
---

# Co-degree conditions for fault-tolerant mutual visibility

## Verified locator

[arXiv v1](https://arxiv.org/abs/2612.20000v1) · [10.48550/arXiv.2612.20000](https://doi.org/10.48550/arXiv.2612.20000)

Definition 2.1 specifies mutually $k$-clear selected endpoints.
Definition 2.2(ii) specifies the outer rule with at least one selected
endpoint. Both use shortest paths in the original graph and apply to
distinct nonadjacent endpoints. Lemma 4.1 gives the co-degree rule
for both variants. Lemma 6.5 states the triple criterion for mutual
visibility in $K(n,2)$.
[Definitions](https://arxiv.org/html/2612.20000v1#S2) · [Lemma 4.1](https://arxiv.org/html/2612.20000v1#S4.Thmtheorem1) · [Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5)

Problem 1 asks for the mutual and outer maxima for $k\ge 1$,
$7\le n\le 2k+5$, and $k<\binom{n-3}{2}$, with the mutual
case $k=\binom{n-3}{2}-1$ supplied by (23).
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Equation (23)](https://arxiv.org/html/2612.20000v1#S6.E23)

## Reported values and the high-fault strip

Write $B=\binom{n-3}{2}$ and $r=B-1-k$. Cicerone's equation (23)
gives the mutual value $n-1$ for $n\ge 7$ at $r=0$, using the
general-position number from Ghorbani et al. At $n=7$, Table 3 gives
mutual value $11$ for $k=3$ ($r=2$), and its caption gives mutual
values $10$ for $k=4$ ($r=1$) and $6$ for $k=5$ ($r=0$).
These are the finite entries in the table and caption that overlap
the strip $n\ge 7$ and $n\ge 2r+3$.
[Equation (23)](https://arxiv.org/html/2612.20000v1#S6.E23) · [Ghorbani et al.](https://doi.org/10.7151/dmgt.2269) · [Table 3](https://arxiv.org/html/2612.20000v1#S6.T3)

Proposition 6.7 supplies star and clique lower bounds for the mutual
number. Theorem 6.8 determines both maxima for $k\ge 1$ and
$n\ge 2k+6$. The repository's exact classifications address the
outer maximum and the additional mutual values within the strip
$n\ge 7$ and $n\ge 2r+3$ of Problem 1.
[Proposition 6.7](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem7) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8) · [Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)

## Related almost-intersecting bounds

For $s>13$, Scott and Wilmer's Theorem 4.1 gives $2s+2$ as the sharp
edge bound when every edge has between $1$ and $s$ disjoint companions.
Equality gives $K_{2,s+1}$ up to isolated vertices. Their Theorem 4.2
gives $2s+3$ for a non-star graph with at most $s$ disjoint companions
per edge. Equality gives the join of an edge and $s+1$ independent
points, up to isolated vertices.
[Theorem 4.1](https://arxiv.org/html/1306.4236#S4.Thmtheorem1) · [Theorem 4.2](https://arxiv.org/html/1306.4236#S4.Thmtheorem2)

For pairs on $n\ge 4$ points, the $t=1$ case of Liu, Wang and Yao's
Theorem 1.3 gives the $2s+3$ bound for $s\ge 7$ when some pair of
members is disjoint and every member has at most $s$ disjoint
companions. Equality requires $n\ge s+3$ and the same join.
Their Remark 2 includes the five-clique at $s=3$. In the outer
visibility proof the upper bound on disjoint companions is derived
from the active-triple inequalities in families of size at least
$2r+4$. The mutual proof uses its threshold-two condition directly.
[Theorem 1.3](https://arxiv.org/html/2410.20185v4#S1.Thmthm3) · [Remark 2](https://arxiv.org/html/2410.20185v4#S5)

The bounded follow-up search for the selected source branch and its scope
is recorded with the preregistration. [Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)

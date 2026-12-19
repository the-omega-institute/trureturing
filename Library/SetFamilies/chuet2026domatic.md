---
bibkey: chuet2026domatic
authors: Quentin Chuet, Selma Djelloul, Hoang La, François Pirot, Hossein Zaredehabadi
year: 2026
title: "A Domatic Analogue of χ-Bounded Graph Classes and the Gyárfás–Sumner Conjecture"
doi: 10.48550/arXiv.2606.02030
url: https://arxiv.org/abs/2606.02030v1
claim: "Defines DOM-boundedness by a positive unbounded function of minimum degree and asks in Problem 3 whether split graphs excluding an induced balanced double star are DOM-bounded. Theorem 19 gives a polychromatic coloring criterion in terms of unions of subfamilies of hyperedges."
strata_touched:
  - D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic
license: citation-only
triage: anchor
---

# Chuet et al., domatic bounds and forbidden induced subgraphs

Section 1 defines a domatic coloring by requiring every color in each closed neighborhood.
A class is DOM-bounded if the domatic number of every member is bounded below by a
positive unbounded function of its minimum degree. [Definitions, pp. 1–2](https://arxiv.org/pdf/2606.02030v1#page=1)

Section 8.3 writes $S_{s,t}$ for the double star with $s+t$ leaves and asks in Problem 3
whether $\operatorname{Forb}(S_{r,r})\cap\mathcal S$ is DOM-bounded. The two adjacent
centers in $S_{r,r}$ have $r$ pendant leaves each, and $\mathcal S$ is the class of
split graphs. $\operatorname{Forb}$ denotes exclusion as an induced subgraph.
[Problem 3, p. 19](https://arxiv.org/pdf/2606.02030v1#page=19)

Theorem 6 gives the cograph case, which covers $r=1$.
The obstruction for unrestricted split graphs comes from completing one side of
Theorem 12's bipartite construction to a clique. [§3, Remark 1, p. 6](https://arxiv.org/pdf/2606.02030v1#page=6)

Theorem 19 gives a polychromatic bound for hyperedges via a union-size condition. The companion settlement uses Hall on lists indexed
by missing vertex–color pairs, with a particular color specified by each pair.
[Versioned paper](https://arxiv.org/html/2606.02030v1)

## Verified locator

DOI: 10.48550/arXiv.2606.02030

Source: https://arxiv.org/abs/2606.02030v1

## Literature search

Searches for the paper title, DOM-bounded split graphs, and balanced double stars covered arXiv, citation indexes, and public proof discussions. They found the cograph case and related cover decomposition arguments. The sources checked yielded no proof covering every r. Citation coverage was incomplete. [Preregistration and search scope](https://github.com/the-omega-institute/trureturing/issues/45341) · [Cograph case](https://arxiv.org/pdf/2606.02030v1#page=3) · [Cover decomposition](https://arxiv.org/pdf/1009.6144v3)

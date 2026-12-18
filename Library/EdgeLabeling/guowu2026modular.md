---
bibkey: guowu2026modular
authors: Chunqiang Guo, Baoyindureng Wu
year: 2026
title: "Counterexamples to two conjectures on modular edge colorings of graphs"
doi: 10.48550/arXiv.2608.10687
url: https://arxiv.org/abs/2608.10687v1
claim: "Lemma 3.1 gives a lower bound on the modular chromatic index in terms of k, t and the number of edges inside the specified part X. Problem 5.2 asks whether this bound is sharp."
strata_touched:
  - D5/S3/Combinatorics/Graph/ModularEdgeColoring/Coloring
  - D5/S3/Combinatorics/Graph/ModularEdgeColoring/GuoWuProblem52
license: citation-only
triage: anchor
---

# Counterexamples to two conjectures on modular edge colorings of graphs

## Verified locator

[DOI 10.48550/arXiv.2608.10687](https://doi.org/10.48550/arXiv.2608.10687) · [Version 1 abstract](https://arxiv.org/abs/2608.10687v1)

- The abstract and §1 define the modular chromatic index as the minimum palette size for which each positive local color degree is congruent to one modulo $k$. [Definition, PDF pp. 1–2](https://arxiv.org/pdf/2608.10687v1#page=1)
- Lemma 2.1 gives the local color-degree counts for graphs of positive degrees divisible by $k$ with fewer than $2k$ colors. [Lemma 2.1, PDF p. 4](https://arxiv.org/pdf/2608.10687v1#page=4)
- Section 3 explicitly permits internal edges. Lemma 3.1 gives the lower bound $k+\max\{0,\lceil(t(k-t)-2p_X)/(2k-t)\rceil\}$ for the specified part sizes and degree profile, where $p_X=e(G[X])$. Its proof also gives $e(G[X])=e(G[Y])$. [Lemma 3.1, PDF pp. 4–5](https://arxiv.org/pdf/2608.10687v1#page=4)
- Problem 5.2 asks whether the bound in Lemma 3.1 is sharp. Problem 5.1 separately asks whether the coefficient $4-2\sqrt{2}$ can be improved for $0_k$-graphs with degree set $\{k,2k\}$. [Problems 5.1–5.2, PDF p. 9](https://arxiv.org/pdf/2608.10687v1#page=9)

Liu, Xu and Yang give exact indices for a different bipartite family. Their construction attaches degree-one vertices and consequently falls outside the degree profile of Lemma 3.1 for $k\ge2$. Pith displays a Lean statement for Guo and Wu's general lower bound and statements for lower bounds on examples. The displayed statements give lower inequalities. [Liu–Xu–Yang, Theorem 1.2 and its proof](https://arxiv.org/pdf/2608.02239v1#page=2) · [Pith](https://pith.science/paper/2608.10687)

---
bibkey: yaqubi2026graphicalstirling
authors: Daniel Yaqubi, Madjid Mirzavaziri
year: 2026
title: "On the Graphical r-Stirling Numbers of the First Kind for Specific Graph Families"
doi: 10.48550/arXiv.2602.02046
url: https://arxiv.org/abs/2602.02046v1
claim: "Problem 6.4 asks when the marked and ordinary graphical Stirling numbers of the first kind agree throughout the range 1 ≤ r ≤ k ≤ n."
strata_touched:
  - D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1
license: citation-only
triage: anchor
---

# Graphical Stirling numbers of the first kind

Definition 4.1 supplies the cycle counts. The ordinary count uses cycle
partitions of the labeled vertices of a simple graph on $n$ vertices into
$k$ blocks. The marked count keeps the same objects subject to the
condition that the first $r$ labels belong to distinct blocks.

Each supported cyclic order on a given block contributes separately.
Orders are taken up to cyclic rotation, with the two orientations of a
cycle of length at least three counted separately. Support requires an
edge from each vertex to its successor, including the return to the first
vertex. A singleton needs no edge, and an adjacent pair has one cyclic
order. Thus the contribution of an underlying set partition is the
product of the numbers of supported cyclic orders on its blocks.
On an $m$-element block, $(m-1)!$ counts the cyclic orders before imposing
the graph constraint. For example, on a four-vertex cycle graph the full
vertex block has two supported cyclic orders out of six.

Section 2 specifies oriented Hamiltonian cycles. Theorem 3.7 counts both
orientations on $C_n$, Theorem 3.9 gives the complete-graph multiplicities,
and Theorem 4.3 identifies the marked complete-graph counts with the
classical $r$-Stirling numbers.
[Section 2](https://arxiv.org/pdf/2602.02046v1#page=2) · [Theorem 3.7](https://arxiv.org/pdf/2602.02046v1#page=5) · [Theorem 3.9](https://arxiv.org/pdf/2602.02046v1#page=6) · [Theorem 4.3](https://arxiv.org/pdf/2602.02046v1#page=11)

Table 1 for the wheel $W_4$ in Example 2.3 uses a conflicting count on
page 3. The $k=3$ row of type $(C_3,C_1,C_1)$ assigns one choice to each of
the four triangles through the hub $v_0$ and gives $4$. Each triangle
has two orientations under the convention above, giving $8$ in that row.
[Example 2.3, Table 1, p. 3](https://arxiv.org/pdf/2602.02046v1#page=3)

Taking orbits with their successor maps gives a bijection from supported
permutations to these cycle partitions. Conversely, the chosen successors
on the disjoint blocks define the permutation. The bijection preserves the
number of blocks and the separation of the marked labels. The labels
$1,\ldots,r$ correspond to the vertices of $\mathrm{Fin}(n)$ with
zero-based values below $r$. The Lean theorem permits any marked set of
size $r$.

For fixed $r\geq 1$, Problem 6.4 asks for equality at every $k$ with
$r\leq k\leq n$. This holds exactly when every supported nontrivial cycle
of length at most $n-r+1$ contains at most one marked vertex. Such a cycle
of length $\ell$ can occur in at most $n-\ell+1$ blocks overall, and this
bound is attained by making each remaining vertex a singleton.

## Locator

Version 1, Definition 4.1 and Problem 6.4.
[Versioned source](https://arxiv.org/abs/2602.02046v1) · [DOI](https://doi.org/10.48550/arXiv.2602.02046)

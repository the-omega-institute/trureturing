---
slug: erves-2026-rainbow-total-domination-q1
bibkey: erves2026rainbow
doi: 10.1007/s40840-026-02060-2
url: https://link.springer.com/article/10.1007/s40840-026-02060-2
triage: theorem
motivation_gids:
  - D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.result
---

# Question 1 on rainbow total domination

## Problem

Erveš, Kraner Šumenjak and Tepeh ask whether $\gamma_{k\mathrm{rt}}(G) \ge 2\gamma(G)$ for every finite simple undirected graph $G$ and every integer $k \ge 5$. The domination number $\gamma(G)$ is the minimum size of a set with a neighbor at every vertex outside the set. The rainbow total domination number $\gamma_{k\mathrm{rt}}(G)$ is the minimum total size of vertex labels that are subsets of the $k$ colors. An empty-labeled vertex must see all colors among its neighbors. A singleton-labeled vertex must see its own color at a neighbor. Labels with at least two colors impose no further condition. [Question 1, Section 4](https://link.springer.com/article/10.1007/s40840-026-02060-2#FPar17) · [Source note](../Library/ConceptDynamics/erves2026rainbow.md)

## Motivation

The paper uses monotonicity to reduce a positive answer to the case $k=5$. A counterexample at five colors refutes the full universal claim. [Theorem 8 and Question 1](https://link.springer.com/article/10.1007/s40840-026-02060-2)

## Gap

The parent conjecture allowed $k \ge 4$. Corollary 9 proves the inequality for bipartite graphs and all $k \ge 2$, and Proposition 11 gives a four-color counterexample for unrestricted graphs. The literature search recorded in the preregistration found no answer to the newer question in the works and indices it covered. [Parent conjecture](https://arxiv.org/abs/2003.09470) · [Corollary 9 and Proposition 11](https://link.springer.com/article/10.1007/s40840-026-02060-2) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/43876)

## Route

Use the full depth-five binary tree. Replace each of the 31 internal prefixes $p$ by an adjacent pair $(p,0),(p,1)$ and retain one vertex for each of the 32 leaves. Connect a leaf to $(p,b)$ exactly when its word starts with $pb$. Give both endpoints of a pair the singleton color for their depth and each leaf the empty label. The paired mate supplies the singleton's neighbor, and each leaf sees one color at each of the five depths. The weight is 62.

If a dominating set selects $t>0$ leaves, omitting both endpoints of a pair requires a selected leaf in each of its child subtrees. The trie of the selected leaves has at most $t-1$ branch nodes, so the set selects at least $31-(t-1)$ endpoints as well as $t$ leaves. If it selects zero leaves and at most 31 vertices, it must pick exactly one endpoint of every pair. Following the other endpoint at each depth produces a leaf with no chosen neighbor.

## Falsifier

A violation of the labeling conditions on this graph or a dominating set of size at most 31 would invalidate the certificate.

## Evidence

The kernel-checked result instantiates the universal claim on the constructed graph at $k=5$. The labeling gives $\gamma_{5\mathrm{rt}}(G)\le62$, and the counting proof applies to a minimum dominating set to give $2\gamma(G)\ge64$. The result proves the closed negation of the source claim. Its axiom closure consists of `propext`, `Classical.choice` and `Quot.sound`. [Lean module](../D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.lean) · [Blueprint](../Blueprint/D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.md) · [Frozen state](../Golden/Frozen/state/D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.lean.json)

## Triage

A paper deduction identifies the boundary of the bipartite result. Take leaves starting with $00$ and $01$. They both meet the root's zero endpoint and respectively meet the zero and one endpoints of prefix $0$. Those two endpoints are adjacent, so the five vertices form an odd cycle. Corollary 9 continues to apply on its stated bipartite domain. [Corollary 9](https://link.springer.com/article/10.1007/s40840-026-02060-2)

A second paper deduction extends the construction to every integer $k\ge5$, using a separate depth-$k$ graph for each $k$. Its $2^k-1$ pairs each carry one color at their depth, for weight $2(2^k-1)$. With $t>0$ selected leaves, at most $t-1$ pairs can be omitted, so the dominating set has size at least $(2^k-1)-(t-1)+t=2^k$. With zero selected leaves, a putative set of size at most $2^k-1$ would select exactly one endpoint per pair, again leaving the leaf that follows the other endpoints undominated. Hence $2\gamma(G)\ge2^{k+1}>2(2^k-1)$ in each of these graphs. The Lean settlement certifies the depth-five instance.

## ASSUMED-UNVERIFIED

The literature search establishes its recorded coverage. Completeness of the search and priority of the refutation remain unverified. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/43876)

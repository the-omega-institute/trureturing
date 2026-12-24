---
slug: garrido-2025-up-color-domination-problem-5-4
bibkey: garrido2025upcolordomination
doi: 10.48550/arXiv.2502.07248
url: https://arxiv.org/abs/2502.07248v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/GarridoUpColorDomination.problem_5_4_false
---

# Garrido and coauthors' Problem 5.4 on up-color domination

## Problem

Garrido-Vizuete, Guevara, Márquez and Robles ask in §5, Problem 5.4, p. 22 of arXiv:2502.07248v1:

> Actually, in the proof of Theorem 4.1 we never use more than $2\chi(G)-1$ colors. Is it true that there exists always an $\Omega_{uc}$–domination coloring $c$ of $G$ ($\omega_{uc}(G,c)=\Omega_{uc}(G)$) using fewer than $2\chi(G)$ colors?

For every finite simple undirected graph $G=(V,E)$, the assertion asks for a proper coloring $c:V\to\mathbb N_0$ and a set $D\subseteq V$ such that every $d\in D$ has $c(d)>0$ and every $v\notin D$ has a neighbor $d\in D$ with $c(v)<c(d)$. For every other proper coloring $c':V\to\mathbb N_0$ and every set $D'\subseteq V$ satisfying the same conditions for $c'$, the pair must satisfy $\sum_{v\in D}c(v)\le\sum_{v\in D'}c'(v)$. The image of $c$ must have strictly fewer than $2\chi(G)$ elements. [Problem 5.4](https://arxiv.org/pdf/2502.07248v1#page=22) · [Definitions, pp. 1–3](https://arxiv.org/pdf/2502.07248v1#page=1)

## Motivation

Theorem 4.1 constructs a coloring with at most $2\chi(G)-1$ colors for an upper bound on $\Omega_{uc}(G)$ in its stated domain of connected graphs of order at least five. Problem 5.4 asks whether a coloring with that color budget attains the global minimum. [Theorem 4.1, pp. 11–13](https://arxiv.org/pdf/2502.07248v1#page=11)

## Gap

The counterexample settles Problem 5.4, including its restriction to trees. Sharp upper bounds on the least number of colors in a minimum-weight coloring of arbitrary trees, bipartite graphs, or general graphs remain unresolved here. These questions are related to Problem 5.5. [Problems 5.4–5.5](https://arxiv.org/pdf/2502.07248v1#page=22)

## Route

Take two adjacent centers, three tips at each center, four private leaves at each center and two private leaves at each tip. The resulting tree has $2+6+8+12=28$ vertices. A bipartition supplies two colors and the center edge forces $\chi(G)=2$.

Partition the vertices into eight blocks, one for each nonleaf and its private leaves. Each block contributes at least one. A block of weight one has its nonleaf selected and colored one. If a center is omitted, its four private leaves must be selected, so weight at most eleven forces all other blocks to cost one. This would give the same color to the other center and its tips. If a center is colored one, its four neighboring blocks each cost at least two, so the total is at least twelve. Thus at weight at most eleven the centers are selected with distinct colors at least two.

The centers contribute at least $2+3$ and the tips at least six. Assign colors $2,3$ to the centers, $1$ to the tips and $0$ to the leaves, and select all eight nonleaves. This attains eleven. Equality forces the centers to have colors $2,3$ in either order and all tips to have color $1$. Every leaf lies outside the selected set. The tip leaves have color $0$. Each center leaf has a label below its center's label. Every optimal coloring uses exactly $\{0,1,2,3\}$.

## Falsifier

A feasible pair on the specified tree with weight below eleven would refute the stated minimum. A feasible pair with weight eleven and fewer than four colors would refute color necessity.

## Evidence

The Lean proposition `claim` encodes the universal statement. The designated theorem `problem_5_4_false` has literal type `Not claim`. Its private helpers implement the bipartition, the block argument, and the attaining witness. [Issue #45326](https://github.com/the-omega-institute/trureturing/issues/45326)

## Triage

- **Refuted.** The strict $2\chi(G)$ threshold fails on a tree with chromatic number two.
- **Proved for this tree.** The minimum weight is eleven and every optimal coloring uses exactly four colors. The baseline block charge and the extra charge from the two centers force equality.
- **Proved in the cited paper.** The upper bound from Theorem 4.1 continues to hold on its stated domain.
- **Open here.** The sharp color bounds in the classes raised by Problem 5.5.

## ASSUMED-UNVERIFIED

Publication priority and exhaustive literature coverage remain unverified. The scoped literature findings are recorded in the issue. [Issue #45326](https://github.com/the-omega-institute/trureturing/issues/45326)

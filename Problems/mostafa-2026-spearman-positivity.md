---
slug: mostafa-2026-spearman-positivity
bibkey: mostafa2026cyclomatic
doi: 10.48550/arXiv.2612.25511
url: https://arxiv.org/abs/2612.25511v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.spearman_pos
  - D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest.root_eq_of_reachable
---

# Mostafa Open Problem 1 on Spearman positivity

## Problem

> Does ρ(G) > 0 hold unconditionally for all G ∈ Tₙ ∪ Uₙⁿʳ, or can Spearman’s ρ split signs with Kendall’s τᵦ on a sufficiently large tree or unicyclic graph?

Here the domain consists of finite simple connected unweighted graphs, with either a tree of order at least three or a nonregular unicyclic graph of order at least four. In the second branch, connectedness and equality of edge and vertex cardinalities express unicyclicity, and two vertices of unequal degree express nonregularity. Regular cycles, smaller orders, weighted graphs and higher cyclomatic numbers lie outside the claim. [§6, Problem 1, p. 12](https://arxiv.org/pdf/2612.25511v1#page=12) · [Notation and Theorem 1.1, p. 2](https://arxiv.org/pdf/2612.25511v1#page=2)

## Motivation

Mostafa's Theorem 1.1 gives $\tau_b>0$ on this domain. Strict positivity of Spearman's rho gives the two correlations the same sign. [Theorem 1.1, p. 2](https://arxiv.org/pdf/2612.25511v1#page=2)

## Gap

The Spearman calculation needs a strict covariance bound and a positive Pearson denominator throughout the source domain.

## Route

For each scored vertex, betweenness sums the fraction of shortest paths through that vertex once per unordered pair of distinct endpoints outside it. Path reversal preserves the fraction. Connectedness gives a positive shortest-path count for every pair. Degree and betweenness ties each receive their entire block's average ascending rank. Both rank vectors have mean $(n+1)/2$. [§2.1 and Definition 2.1, p. 4](https://arxiv.org/pdf/2612.25511v1#page=4)

Let $n$ be the order, $l$ the number of leaves, $h$ the number of vertices of degree at least three, and $z$ the number of zero-betweenness vertices. The handshake identity gives $h\le l$. Every leaf has zero score, every hub has positive score, and $0<l\le z<n$. In a tree, a vertex of degree at least two has two nonadjacent neighbors, so their length-two geodesic gives positive score. In the nonregular unicyclic case, a cycle vertex has degree at least three. Its positive score gives $z<n$, and the handshake identity gives a leaf. The shared native graph support supplies the unicyclic cycle and attachment facts. [Frozen native forest interface](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest.lean.json)

Double the centered midranks and shift the degree ranks by $h-l$. The shift sets the degree-two contribution to zero and leaves the dot product unchanged because the centered score ranks sum to zero. The leaves contribute $l(h-n)(z-n)$. The shifted ranks of the hubs are positive and sum to $h(n-l)$. Every positive score has doubled centered rank at least $2z+1-n$. Together these bounds give
$$
4\sum_v (R_d(v)-(n+1)/2)(R_b(v)-(n+1)/2)
\;\ge\; n(l-h)(n-z)+h(n-l)(z+1)>0.
$$
For $h=0$, the first term is positive. For $h>0$, the second term is positive and the first is nonnegative. A positive dot product forces both centered sums of squares to be positive, hence the real Pearson denominator and Spearman's rho are positive.

## Falsifier

An eligible graph with a zero centered sum of squares for either midrank vector, or with both sums positive and $\rho(G)\le 0$, would falsify the claimed result.

## Evidence

The Lean result gives the two positive sums of squares and strict positivity of rho on the full source domain. The absence of a sign split follows by combining it with the paper's separate Kendall positivity theorem. [Lean theorem](../D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.lean) · [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.md) · [Theorem 1.1](https://arxiv.org/pdf/2612.25511v1#page=2) · [Issue #45199](https://github.com/the-omega-institute/trureturing/issues/45199)

The typed Blueprint resolution points to `D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearman.spearman_pos`.

## Triage

Theorem. The strict rank inequality applies at every eligible order.

## ASSUMED-UNVERIFIED

The §3.9 register audit has a checked terminal dependent-family proof. Lawful enrolled readouts, source occurrence selectors, and current `declared_validated` bindings for the 25 public theorems remain outstanding. [Reg #45212](https://github.com/the-omega-institute/trureturing/issues/45212)

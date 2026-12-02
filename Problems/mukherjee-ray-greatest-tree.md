---
slug: mukherjee-ray-greatest-tree
bibkey: mukherjeeray2026greatesttree
doi: null
url: https://arxiv.org/html/2611.10985v2#S6.Thmtheorem1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.result
  - D5/S3/Combinatorics/Graph/ZeroForcing/SpiderConnectedForcing.result
---

# Eventual absence of a coefficientwise greatest tree

## Problem

Sanjay Mukherjee and Papi Ray, *On the connected zero forcing polynomial of
finite trees*, arXiv:2611.10985v2, §6, Conjecture 6.1, first sentence, printed
page 24.

> For p ≥ 5, there exists a sufficiently large integer N (depending on p) such that, for every n ≥ N, there is no unique tree T ∈ 𝔗ₙ,ₚ satisfying T ≥ T′, for every T′ ∈ 𝔗ₙ,ₚ.

The original arXiv version states the same sentence as Conjecture 5.1 in
§5 on printed page 20. The first version was submitted on 7 November 2026
and the second on 25 November 2026. [Original version](https://arxiv.org/html/2611.10985v1#S5.Thmtheorem1) ·
[Version 2 and verified locator](../Library/Rewriting/mukherjeeray2026greatesttree.md)

## Motivation

Write $z_c(T;k)$ for the number of $k$-vertex sets whose induced subgraph is
connected and whose colors spread to the whole tree by repeated
unique-uncolored-neighbor forces. A greatest tree would simultaneously maximize
$z_c(T;k)$ at every degree in the class of $n$-vertex trees with $p$ leaves.
The paper establishes sharp coefficient bounds for small leaf counts and
asks what happens once $p\ge 5$. [Paper](https://arxiv.org/html/2611.10985v2)

## Gap

Brimkov’s 2017 thesis gives the spider enumeration in Proposition 7.11.
Brimkov, Davila, and Schuerger identify mandatory vertices and give spider
and general tree enumeration in Lemma 14, Proposition 17, and Theorem 18.
Settling the quantified sentence requires a strict coefficient comparison
against every candidate tree of the prescribed order and leaf count.
[#35743, including literature and repository search](https://github.com/the-omega-institute/trureturing/issues/35743) ·
[Tree enumeration](https://arxiv.org/abs/2507.11194v1)

## Route

1. Each connected forcing set contains the subtree spanned by the branching
   vertices. The remaining components are pendant paths, one per leaf.
   Intersecting with each path gives a prefix. When the subtree contains at
   least two vertices, the total count is bounded by a product of $p$
   positive prefix counts whose sum is at most $n+p-2$.
2. Maximize the product at sum $n+p-2$ by balancing its factors, then add
   one to a smallest factor to obtain the prefix counts of a spider of
   order $n$. If $B=\binom p2$, the threshold gives a lower bound
   $s\ge B+1$ on its factors, with the incremented factor at most $s+1$.
   The union bound over $B$ pairs of empty prefixes and
   $s^2>B(s+1)$ show that the loss from illegal prefixes is strictly below
   the gain from the increment. The spider has a strictly larger total
   and therefore a strictly larger coefficient at some degree.
3. A tree with one branching vertex is a spider and has degree-$p$
   coefficient $p$. A tree with two adjacent centers carrying two and
   $p-2$ legs has degree-$p$ coefficient $2(p-2)$. A set counted at that
   degree contains both centers and the first vertex of every leg except
   one at each center. Since $p\ge5$, the two-center tree wins at degree
   $p$. Both comparison trees have order $n$ and precisely $p$ leaves.

## Falsifier

A finite tree with $p\ge5$ degree-one vertices and
$n\ge p\binom p2+1$ vertices that dominates every tree with the same two
counts at every degree would refute the theorem.

## Evidence

The pinned Mathlib build proves that for every natural $p\ge5$ and
$n\ge p\binom p2+1$, and for every finite simple tree $T$ of order $n$ with
$p$ degree-one vertices, there exist a finite simple tree $U$ with those
same counts and a natural $k$ such that $z_c(T;k)<z_c(U;k)$. The theorem
uses native finite-vertex and leaf counts. Its module statement ID is
`sha256:8272a1b976d165d38cbcd0418883dce2a7124557f0c83609e0b49033304c7a32`.
[Lean proof](../D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.lean)

## Triage

`theorem`

### What the settlement shows

**Proved.** For each $p\ge5$, $N=p\binom p2+1$ suffices for the first
sentence of Conjecture 6.1. At every order at least $N$, no tree in the
specified class is coefficientwise greatest. The proof uses total counts
against trees with several branching vertices and the degree-$p$
coefficient against spiders.
[`GreatestTreeObstruction.result`](../D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.lean)

**Open.** The least valid threshold and the qualitative growth of the
number of incomparable maximal elements on printed page 25 remain open
in this settlement. The unicyclic and varying-leaf-count questions in
Problems 6.2 and 6.3 retain their separate scope. [Concluding remarks](https://arxiv.org/html/2611.10985v2#S6)

## ASSUMED-UNVERIFIED

Priority beyond the literature and repository records inspected for the
preregistration is unverified. [Search scope](https://github.com/the-omega-institute/trureturing/issues/35743)

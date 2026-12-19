---
slug: belavadi-cameron-question-one-induced-c4
bibkey: belavadicameron2025kempe
doi: 10.48550/arXiv.2512.00695
url: https://arxiv.org/abs/2512.00695v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kempe/Swaps.exists_perm_of_equivalent
  - D5/S3/Combinatorics/Graph/Kempe/VoltageCover.exists_prime_cover
---

# Belavadi–Cameron Question 1 for induced-C₄-free graphs

## Problem

Question 1 asks, “Where H is either C₄ or 3K₁, is there a constant c ≥ 0
such that for every k-colourable H-free graph G the set of all
(k + c)-colourings of G forms a Kempe class?”
This dossier concerns the $H=C_4$ branch.
[Primary source, page 10](https://arxiv.org/pdf/2512.00695v1#page=10)

## Motivation

The graphs are finite and simple. The palette counts available labels.
A Kempe swap acts on one connected component of the subgraph induced
by the two chosen color classes. Both directions of a swap are legal,
so finite swap reachability determines the classes.
[Primary source, page 1](https://arxiv.org/pdf/2512.00695v1#page=1)

## Gap

The uniform slack is quantified before the graph and the colorability bound.
To refute it, for every $c\in\mathbb N$ one needs a finite induced-C₄-free
graph and two proper colorings with the same palette $k+c$, where
the graph is $k$-colorable.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/45880)

## Route

Use $m=\max(4,c+3)$ and the direct product $K_m\times K_3$.
Assign opposite signed powers of two to the two orientations of each
base edge and take a prime cyclic voltage cover. Nonempty closed trails
have nonzero voltage, so a four-cycle cannot lift from a four-cycle.
Neighborhood injectivity excludes backtracking in the projection of a
four-cycle. For each pair of first-coordinate colors, the six-cycle
in that restriction generates all sheets and makes the lifted restriction
connected. Finite Kempe swaps therefore preserve the use of all $m$ labels.
The second-coordinate coloring uses only three labels, and $k=m-c\ge 3$.

## Falsifier

A swap sequence from the first-coordinate coloring to the second-coordinate
coloring would violate preservation of surjectivity.

## Evidence

The theorem `counterexample` excludes ordinary copies of
`SimpleGraph.cycleGraph 4` and works for every nonnegative slack.
The theorem `result` negates `Claim`, whose forbidden pattern uses
`SimpleGraph.IsIndContained`.
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.md)

## Triage

The induced-C₄-free branch has a negative answer. The induced-3K₁-free
branch is outside this dossier.

## ASSUMED-UNVERIFIED

Literature priority beyond the preregistration and the scoped forward
citation search is unverified.

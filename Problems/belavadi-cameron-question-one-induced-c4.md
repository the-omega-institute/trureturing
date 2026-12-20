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

Fix $k=3$ and $m=3+c$. The direct product $K_3\times K_m$ and
its two coordinate colorings occur in the proof of Theorem 4(ii) of
De Meyer, Legrand-Duchesne, León, Planken and Tamitegama,
*A Recolouring Version of a Conjecture of Reed*, arXiv:2502.10147v1,
§3.3. Their frozen-coloring criterion in §1.1 is invariance of the color
partition under Kempe changes, and §2, Lemma 2.1 uses the connected
two-color restrictions. Belavadi and Cameron's Lemma 1 applies this
partition obstruction. Their Lemma 3 and Corollary 1 on page 3 already
settle zero slack for induced-C₄-free graphs.
[Theorem 4(ii) proof](https://arxiv.org/html/2502.10147v1#S3.SS3)
· [Belavadi and Cameron, page 3](https://arxiv.org/pdf/2512.00695v1#page=3)
· [Library note](../Library/AdjacencyProduct/demeyer2025recolouring.md)

For $m\ge 4$, the base product contains an induced four-cycle formed
from two distinct rows with two disjoint pairs of columns.
Use the transposed product $K_m\times K_3$ as the base of the lift.
Assign opposite signed powers of two to the two orientations of each
base edge and take a prime cyclic voltage cover. Nonempty closed trails
have nonzero voltage. Neighborhood injectivity ensures a putative
lifted four-cycle projects to a nonempty closed trail of zero voltage,
which is impossible. For each pair of first-coordinate colors, the six-cycle
in that restriction generates all sheets and makes the lifted restriction
connected. Finite Kempe swaps therefore preserve the color partition
of the first-coordinate coloring. The second-coordinate coloring is
embedded in the same palette of size $m$.

## Falsifier

A swap sequence from the first-coordinate coloring to the second-coordinate
coloring would preserve equality of the colors of the cover vertices
$((0,0),0)$ and $((0,1),0)$. Their second-coordinate colors are distinct.
This obstructs equivalence even when $m=3$.

## Evidence

The theorem `counterexample` excludes ordinary copies of
`SimpleGraph.cycleGraph 4` and works for every nonnegative slack with
$k=3$.
The theorem `result` negates `Claim`, whose forbidden pattern uses
`SimpleGraph.IsIndContained`.
[Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Kempe/BelavadiCameron.md)

## Triage

The induced-C₄-free branch has a negative answer. The induced-3K₁-free
branch is outside this dossier.

## ASSUMED-UNVERIFIED

Literature priority for the four-cycle-free lifting construction beyond
the cited product and scoped forward citation search is unverified.

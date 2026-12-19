---
slug: agarwal-basak-dubey-ghosh-ladder-cut4-shellability
bibkey: agarwalbasakdubeyghosh2026laddercuts
doi: 10.48550/arXiv.2612.16996
url: https://arxiv.org/abs/2612.16996v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/LadderCut/LadderCut3Shelling.sourceCut3_shellable
---

# Shellability of the four-cut complexes of circular and Möbius ladders

## Problem

Question 9.3 of Agarwal, Basak, Dubey and Ghosh asks whether the $k$-cut complex
of either ladder on $2n$ vertices is shellable for all $n\ge5$ and
$3\le k\le 2n-5$. Fix $k=4$, which belongs to this range for every
$n\ge5$. A facet is the complement of a four-vertex set inducing a
disconnected subgraph. The seam parameter is false for the circular ladder
and true for the Möbius ladder. [Question 9.3](https://arxiv.org/html/2612.16996v1#S9.Thmtheorem3) · [Paper note](../Library/TriangleFreeGraphs/agarwalbasakdubeyghosh2026laddercuts.md)

## Motivation

The paper gives the homotopy type in the range of Question 9.3 and reports
computational shelling orders for both seams at $n=5,6$. An exchange order
valid for arbitrary $n$ establishes shellability at $k=4$. The physical rows
reuse the model for the three-cut result. [Theorem 1.1 and Section 9.3](https://arxiv.org/html/2612.16996v1) · [Three-cut shellability](agarwal-basak-dubey-ghosh-ladder-cut3-shellability.md)

## Gap

The computations in Section 9.3 leave the uniform $k=4$ case of Question 9.3.
For every $n\ge5$ and both seams, the exchange criterion requires an earlier
singleton exchange for every earlier and later pair of disconnected four-sets.
[Section 9.3](https://arxiv.org/html/2612.16996v1#S9.SS3) · [Exchange criterion](../D5/S3/Combinatorics/Graph/CutComplex/CutShelling.lean)

## Route

1. Order the physical vertices $a_0,a_1,\ldots,a_{n-1},b_{n-1},\ldots,b_0$.
   Write $q$ for the seam neighbor of $a_0$ and $e$ for its rung mate.
   A vertex before all four members of a disconnected four-set can be blocked
   from replacing any one member only if the set consists of an isolate and
   an induced three-vertex path. The inserted vertex must see the isolate and
   the two leaves. Every vertex except $a_0$ has an earlier neighbor. At
   $a_0$ the two squares on the first rung yield the blocked targets
   $\{a_1,b_0,q,b_1\}$ and $\{a_1,b_0,q,e\}$.
2. Order disconnected four-sets by their minimum. Put the second blocked
   target last in its minimum block. Within an ordinary block, compare
   the number of neighbors of the minimum, the neighbor subset, then the
   tail. When there is one common neighbor, prioritize its nonneighbors
   in the tail.
3. For earlier $S$ and later $T$, find $U$ earlier than $T$ and
   $w\in S\setminus T$ with $U\setminus T=\{w\}$. With different
   minima and an ordinary target, insert the earlier minimum. At either
   blocked target, $S\setminus T$ must contain a vertex other than
   $a_0$, since a replacement using $a_0$ cannot equal the
   disconnected set $S$. The two target repairs use such a vertex.
   For equal minima, the neighbor and tail comparisons give a
   replacement that respects the order, with the last target handled
   by its own repair.
4. Take complements. The identities $T^c\setminus S^c=S\setminus T$ and
   $T^c\setminus U^c=U\setminus T$ give the earlier ridge containing
   $T^c\cap S^c$. [Obstructions](../D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Obstructions.lean) · [Order](../D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Order.lean) · [Exchange criterion](../D5/S3/Combinatorics/Graph/CutComplex/CutShelling.lean)

## Falsifier

An admissible earlier and later pair with no earlier singleton exchange
would falsify the proposed order. A ladder in the stated range whose
four-cut complex admits no shelling would refute the scoped claim.

## Evidence

`BipartiteLadder.rowGraph_hasCutShelling_four` takes the size $n$, a proof of
$5\le n$, and the Boolean seam. It applies the ordered deleted-set exchange
criterion to `HexFour.HasCutShelling` for the corresponding physical row graph
with four deleted vertices. [Lean theorem](../D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling.lean)

The two source registrations cover `LadderBlockedFour.blocked_iff_path_of_degree_le_three`
and `BipartiteLadder.rowGraph_hasCutShelling_four`. The final combined
cut-complex audit report records 12 valid registrations and 85 declarations
pending owner-scoped four-slot evidence. [Obstruction registration](../Reg/D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Obstructions.lean) · [Shellability registration](../Reg/D5/S3/Combinatorics/Graph/LadderCut/LadderCut4Shelling.lean) · [Issue #43776](https://github.com/the-omega-institute/trureturing/issues/43776)

## Triage

The theorem settles the $k=4$ specialization of Question 9.3 for both seams.
The specialization at $k=3$ has its own theorem and dossier.
[Three-cut shellability](agarwal-basak-dubey-ghosh-ladder-cut3-shellability.md)

## ASSUMED-UNVERIFIED

The source comparison is scoped to arXiv:2612.16996v1. Priority in the wider
literature remains unverified. [Paper note](../Library/TriangleFreeGraphs/agarwalbasakdubeyghosh2026laddercuts.md)

---
slug: chandrakar-2025-question-5-1-k4
bibkey: chandrakar2025hexagonalgridcuts
doi: 10.48550/arXiv.2512.21755
url: https://arxiv.org/pdf/2512.21755v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.result
---

# Chandrakar’s Question 5.1 at $k=4$

## Problem

Himanshu Chandrakar asks, “Is $\Delta_k(H_{1\times m\times n})$ shellable for all $m,n\ge1$ and $k\ge4$?” Fix $k=4$. For every $m,n\ge1$, is $\Delta_4(H_{1\times m\times n})$ shellable for the graph with the one-based labels and four edge families of Definition 2.1? [Question 5.1, p. 17](https://arxiv.org/pdf/2512.21755v3#page=17) · [Definition 2.1, p. 4](https://arxiv.org/pdf/2512.21755v3#page=4)

Definition 2.5 takes the complements of disconnected induced four-sets as facets. A disconnected deleted set contributes the empty face even if its complement is empty. When no such deleted set exists, the face family is void and the empty facet order is a shelling under §2.3.1. [Definition 2.5 and §2.3.1, p. 6](https://arxiv.org/pdf/2512.21755v3#page=6)

## Motivation

The frozen bipartite-ladder result determines a cut complex’s homotopy type using its labelled facets and explicit elementary collapses. Here the objective is a shelling order of all facets. As each facet is indexed by the set of vertices it omits, the ordering problem can be posed on disconnected induced four-sets. [Bipartite ladder theorem](../D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.lean) · [Frozen record](../Golden/Frozen/state/D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderCircles.lean.json)

## Gap

Theorem 3.9 gives shellability of the same labelled family at $k=3$. The literature compared in the companion note includes larger cut sizes on two-row rectangular grids and shellability results for complete bipartite graphs. The scope here is uniform in both dimensions of the hexagonal grid at $k=4$. [Theorem 3.9, p. 11](https://arxiv.org/pdf/2512.21755v3#page=11) · [Literature comparison](../Library/TriangleFreeGraphs/chandrakar2025hexagonalgridcuts.md)

## Route

Order the disconnected four-sets by minimum vertex. Within a block compare the number of neighbors of the minimum, the neighbor set, and the tail, in that order. For a common singleton neighbor set, rank tail vertices by putting the sole neighbor’s nonneighbors first. The same-minimum proof gives an earlier disconnected replacement within that block. For different minima, insert the earlier minimum into the later set. If every deletion from the later set then gives a connected four-set, the inserted vertex has four neighbors in that set or the graph contains a four-cycle. Thus maximum degree at most three and absence of four-cycles give the exchange for every earlier–later pair. [Same-minimum comparison](../D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.lean) · [Four-set ordering and exchanges](../D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling.lean)

For earlier $S$ and later $T$, the exchange yields $U$ earlier than $T$ with $U\setminus T=\{w\}$ for some $w\in S\setminus T$. The complements all have the same size and exhaust the facets. They satisfy $U^c\cap T^c=T^c\setminus\{w\}$ with $w\in T^c\setminus S^c$, which is criterion $(*)$. The labelling $v\mapsto v.\mathrm{val}+1$ matches the paper’s four edge families, including the empty fourth family at $n=1$. The edge ranges give degree at most three and exclude four-cycles by ruling out a rectangle across the two label halves. [Exchange-to-facet bridge](../D5/S3/Combinatorics/Graph/CutComplex/CutShelling.lean) · [Labelled graph](../D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.lean) · [Criterion $(*)$, p. 6](https://arxiv.org/pdf/2512.21755v3#page=6)

## Falsifier

A positive pair $m,n$ whose four-cut complex admits no shelling would refute the scoped claim. An earlier–later pair with no earlier disconnected replacement satisfying the singleton difference would refute the proposed order.

## Evidence

The labelled theorem `ChandrakarHex.hasCutShelling_four` has implicit natural-number parameters `m n`, hypotheses `1 ≤ m` and `1 ≤ n`, and conclusion `HexFour.HasCutShelling (ChandrakarHex.hex m n) 4`. It applies the theorem for finite simple graphs with decidable vertex equality and adjacency, maximum degree at most three, and no four-cycle. The latter excludes four-cycles with or without chords. [Labelled theorem](../D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.lean) · [General theorem](../D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling.lean)

The Mathlib axiom closure reported by `#print axioms` for each of the four D5 declarations below is `propext`, `Classical.choice`, and `Quot.sound`. Each Reg mirror carries a typed `source-equivalence` bridge for the listed theorem’s full telescope. The selected occurrence identifies the readout under that telescope. Each mirror records the residual continuation as unknown.

| D5 declaration | Selected source occurrence | Reg mirror |
| --- | --- | --- |
| `HexFour.hasCutShelling_iff_exists_exchange_order` | Graph `G` in `HasCutShelling G k` on the left of the equivalence, with existence of an exchange order on the right | [CutShelling](../Reg/D5/S3/Combinatorics/Graph/CutComplex/CutShelling.lean) |
| `HexFour.exchange_same_minimum` | `S.val` in the `SameMinimumBefore` hypothesis, with the graph and both sets in scope | [FourSameMinimum](../Reg/D5/S3/Combinatorics/Graph/CutComplex/FourSameMinimum.lean) |
| `HexFour.hasCutShelling_four_of_maxDegree_le_three` | Graph `G` in `HasCutShelling G 4`, with the degree and no-four-cycle hypotheses retained | [FourCutShelling](../Reg/D5/S3/Combinatorics/Graph/CutComplex/FourCutShelling.lean) |
| `ChandrakarHex.hasCutShelling_four` | `hex m n` with dependent state `hex m` and the two positive dimension hypotheses retained | [ChandrakarHex](../Reg/D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.lean) |

The labelled mirror’s dependence proof uses the exact grid instance $(m,n)=(1,1)$. The exchange mirror applies the bridge to the complete graph on six vertices, where there are no disconnected four-sets and the exchange condition is vacuous. [Labelled mirror](../Reg/D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.lean) · [Exchange mirror](../Reg/D5/S3/Combinatorics/Graph/CutComplex/CutShelling.lean)

## Triage

The labelled theorem gives an affirmative answer at $k=4$ for every positive pair of dimensions. Its proof also yields the sufficient conditions of maximum degree at most three and no four-cycle for the four-cut complexes of finite simple graphs. The Scribe resolution claim links the $k=4$ dossier to the labelled theorem. Question 5.1 as printed additionally ranges over all $k\ge5$. [Scribe declaration](../Blueprint/D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.scribe.cs) · [Question 5.1, p. 17](https://arxiv.org/pdf/2512.21755v3#page=17)

## ASSUMED-UNVERIFIED

The comparison with the related papers uses the descriptions in the v3 introduction and §5. The full statements in those papers and broader citation coverage were not verified, so literature priority is undetermined. [Introduction, pp. 1–2](https://arxiv.org/pdf/2512.21755v3#page=2) · [§5, p. 17](https://arxiv.org/pdf/2512.21755v3#page=17)

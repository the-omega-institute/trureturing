---
slug: chandrakar-2025-question-5-1-k5
bibkey: chandrakar2025hexagonalgridcuts
doi: 10.48550/arXiv.2512.21755
url: https://arxiv.org/pdf/2512.21755v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.hasCutShelling_four
---

# Chandrakar’s Question 5.1 at $k=5$

## Problem

Fix $k=5$ in Question 5.1. For every $m,n\ge 1$, is $\Delta_5(H_{1\times m\times n})$ shellable for the labelled graph of Definition 2.1? The facets are the complements of the disconnected induced five-sets. Section 2.3.1 regards the void complex as shellable. [Question 5.1, p. 17](https://arxiv.org/pdf/2512.21755v3#page=17) · [Definition 2.1, p. 4](https://arxiv.org/pdf/2512.21755v3#page=4) · [Definition 2.5 and §2.3.1, p. 6](https://arxiv.org/pdf/2512.21755v3#page=6)

## Motivation

The four-cut result orders disconnected deleted sets and translates their exchanges to facet intersections by complementation. Five deleted vertices require a finer comparison within each block of sets with a common least vertex. [Four-cut result](chandrakar-2025-question-5-1-k4.md) · [Exchange criterion](../D5/S3/Combinatorics/Graph/CutComplex/CutShelling.lean)

## Gap

The preprint proves shellability for $k=3$ in Theorem 3.9. The present question covers $k=5$ uniformly in both dimensions of the same labelled grid. [Theorem 3.9, p. 11](https://arxiv.org/pdf/2512.21755v3#page=11)

## Route

Order the disconnected five-sets by least vertex. For a common least vertex compare the neighbor sets by size and lexicographic order, then compare the contacts in the same way, then the free sets by their rank. For different least vertices, insert the earlier least vertex into the later set. The degree bound and four-cycle exclusion imply that if every one-element replacement were connected, there would be a five-cycle through the inserted vertex. In the common-minimum case, the exchange uses the equal-neighbor and different-neighbor theorems. [Same neighbors](../D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.lean) · [Different neighbors](../D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.lean) · [Exchange order](../D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling.lean)

For every earlier $S$ and later $T$, the order yields an earlier $U$ with $U\setminus T=\{w\}$ for some $w\in S\setminus T$. Consequently $U^c\cap T^c=T^c\setminus\{w\}$ and $w\in T^c\setminus S^c$. The canonical equivalence supplies the shelling of all facet complements, including the empty order for a void complex. [Facet equivalence](../D5/S3/Combinatorics/Graph/CutComplex/CutShelling.lean) · [Criterion $(*)$, p. 6](https://arxiv.org/pdf/2512.21755v3#page=6)

## Falsifier

A positive pair $m,n$ whose five-cut complex has no shelling would refute the claim. A pair of compared disconnected sets with no admissible exchange would refute the proposed order.

## Evidence

The proved result `D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive.hasCutShelling_five` has conclusion `HexFour.HasCutShelling (ChandrakarHex.hex m n) 5` under `1 ≤ m` and `1 ≤ n`. The underlying graph has the one-based labels of Definition 2.1. All its edges cross the two halves of those labels. Therefore every closed walk has even length. The degree bound and four-cycle exclusion come from the four edge families. [Labelled theorem](../D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive.lean) · [Graph definition](../D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHex.lean)

The equal-neighbor and mixed-neighbor replacements give the common-minimum exchange. For distinct minima, blocked insertion forces a five-cycle through the inserted vertex. In the labelled graph, the two label halves give a bipartite coloring, which precludes an odd closed walk and supplies the five-cycle exclusion. The equal-neighbor partition also reconstructs a set from its minimum, neighbors, contacts and free vertices. This reconstruction proves that the order key is injective. [Issue #43663](https://github.com/the-omega-institute/trureturing/issues/43663)

The five registrations below reconstruct their respective source telescopes and record an unknown residual continuation. The promoted theorem `HexFour.eligibleTail_exchange` and the promoted graph lemmas `ChandrakarHex.adj_iff`, `ChandrakarHex.edge_sides`, `ChandrakarHex.maxDegree_le_three` and `ChandrakarHex.noFourCycle` still need owner-scoped four-slot evidence. [Issue #43663](https://github.com/the-omega-institute/trureturing/issues/43663)

| D5 declaration | Selected occurrence | Reg mirror |
| --- | --- | --- |
| `HexFive.reconstruct_free` | The original finite set on the left of the reconstruction equality | [FiveSameMinimum](../Reg/D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.lean) |
| `HexFive.exchange_same_neighbors` | `S.val` in the order hypothesis, with the equal-neighbor hypothesis retained | [FiveSameMinimum](../Reg/D5/S3/Combinatorics/Graph/CutComplex/FiveSameMinimum.lean) |
| `HexFive.exchange_mixed_neighbors` | `S.val` in the order hypothesis, with the unequal-neighbor and local five-cycle hypotheses retained | [FiveMixedNeighbors](../Reg/D5/S3/Combinatorics/Graph/CutComplex/FiveMixedNeighbors.lean) |
| `HexFive.hasCutShelling_five_of_maxDegree_le_three` | `G` in the shellability conclusion, with all degree and cycle hypotheses retained | [FiveCutShelling](../Reg/D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling.lean) |
| `ChandrakarHex.hasCutShelling_five` | `hex m n` in the conclusion, with dependent state `hex m` and both dimension hypotheses retained | [ChandrakarHexFive](../Reg/D5/S3/Combinatorics/Graph/CutComplex/ChandrakarHexFive.lean) |

## Triage

### What the settlement shows

The exchange proof gives the sufficient conditions of maximum degree at most three and absence of four- and five-cycles for finite simple graphs. It permits triangles and requires no grid coordinates. The labelled theorem answers the $k=5$ case for all positive dimensions. The independently established $k=4$ result and the paper’s $k=3$ theorem concern the same labelled graph. The cases $k\ge 6$ of Question 5.1 remain open here. [General theorem](../D5/S3/Combinatorics/Graph/CutComplex/FiveCutShelling.lean) · [Four-cut result](chandrakar-2025-question-5-1-k4.md) · [Question 5.1, p. 17](https://arxiv.org/pdf/2512.21755v3#page=17)

## ASSUMED-UNVERIFIED

The bounded literature screen leaves priority undetermined. [Literature note](../Library/TriangleFreeGraphs/chandrakar2025hexagonalgridcuts.md)

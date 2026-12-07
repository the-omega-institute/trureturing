---
slug: paleta-2026-problem-57-unbounded-repair-spread
bibkey: paleta2026perfectcoderepair
doi: 10.48550/arXiv.2611.41121
url: https://arxiv.org/pdf/2611.41121v1#page=19
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cyclic_family
---

# Unbounded repair spread in Paleta’s Problem 57

## Problem

Leonard M. Paleta, *Maximum Edge Repair Costs of Perfect Codes*, arXiv:2611.41121v1, printed page 19, states Problem 57 as follows.

> Characterize the connected graphs with $R_{\min}(\Gamma)=R_{\max}(\Gamma)<\infty$, and determine whether $\sigma_R(\Gamma)$ is unbounded among connected fully edge-repairable graphs.

The second clause is the sole target of this dossier. For every natural bound $M$, it asks for a finite simple connected graph with an edge and a perfect code, with a perfect code surviving every single-edge deletion and with $R_{\max}-R_{\min}>M$. Natural bounds suffice since they are cofinal among real bounds. [Versioned source](https://arxiv.org/pdf/2611.41121v1#page=19)

## Motivation

A perfect code meets each closed neighborhood exactly once. The cost of a failed edge for an initial code is the smallest symmetric-difference size to any code in the graph with that edge deleted. The worst cost of an initial code is the maximum over edges. The two extrema are the minimum and maximum of these worst costs over initial perfect codes. Full edge repairability makes all of these costs finite.

## Gap

Theorem 42 characterizes the codes that survive edge deletion in a regular graph of degree at least two. Corollary 43 bounds finite worst costs between $2$ and $2|V|/(d+1)$. Unbounded spread requires a family with both ends attained in each graph, together with connectedness and repairs for every edge. [Theorem 42 and Corollary 43](https://arxiv.org/pdf/2611.41121v1#page=15)

## Route

For each positive $k$, take $k$ disjoint triangles and add pairs $b_i,c_i$ with cyclic indices. Join $b_i$ to triangle $i$ and $c_i$ to triangle $i+1$, and join $b_i$ to $c_i$. The graph is connected, quartic and has $5k$ vertices. The closed-neighborhood equations force all triangle occupancies to agree, all $b_i$ occupancies to agree, and all $c_i$ occupancies to agree. The three occupancies sum to one. The codes are the triangle transversals and the two codes containing all vertices of a single bridge role.

After deleting an edge, surviving codes are exactly the original codes avoiding both endpoints. An avoiding transversal always exists. A transversal hit by the edge needs one replacement, of cost two. When a bridge code is hit, the surviving codes are disjoint from it and have size $k$, giving cost $2k$. An edge joining a selected triangle vertex to its bridge neighbor and an edge joining the two bridge roles attain the respective worst costs.

## Falsifier

A failed edge without an avoiding transversal, a perfect code outside the three classes, or failure of either attaining edge would invalidate the proposed family argument.

## Evidence

The Lean theorem `cyclic_family` proves the classification, connectivity, quartic degree, full repairability and attained extrema $2$ and $2k$ for every positive $k$. The theorem `repair_spread_unbounded` chooses $k=M+2$ and supplies the graph, a specific edge, an initial code, repairs and the strict bound on the difference. [Source note](../Library/Hamming/paleta2026perfectcoderepair.md)

## Triage

The unboundedness clause holds even for quartic graphs. The same graph attains both ends of the paper’s finite-cost bound. At $k=1$ the graph is $K_5$ and both extrema are two. The equal-finite-extrema characterization in the first clause remains open in this settlement.

## ASSUMED-UNVERIFIED

Literature priority remains unverified. The source audit checked arXiv version history and Crossref and found no later version or matching journal record in that scope. Citation-service rate limits prevented a complete citation audit. [arXiv record](https://arxiv.org/abs/2611.41121)

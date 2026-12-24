---
slug: shallcross-et-al-2025-fastest-mobile-position-coverage
bibkey: shallcross2025mobileposition
doi: 10.48550/arXiv.2507.16622
url: https://arxiv.org/abs/2507.16622v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.result
---

# Fastest ordinary coverage in Shallcross et al. Problem 8.2

## Problem

The last sentence of Problem 8.2 asks “Is the fastest solution always attained by a configuration with the largest number of robots?” For each of general position and mutual visibility, let a feasible team size be one that admits ordinary coverage of a finite connected simple graph. Let $T_G(k)$ be the minimum number of individual legal slides over all covering runs of size $k$, and let $M(G)$ be the largest feasible size. The proposed assertion is $T_G(M(G))\le T_G(k)$ for every such graph and feasible $k$. A tie qualifies. Initially occupied vertices count as visited and the initial configuration may vary. Each vertex need only be visited by some robot. [Problem 8.2, p. 24](https://arxiv.org/pdf/2507.16622v1#page=24) · [Definitions 2.1–2.3, p. 4](https://arxiv.org/pdf/2507.16622v1#page=4) · [Issue #45367](https://github.com/the-omega-institute/trureturing/issues/45367)

## Motivation

The source distinguishes collectively visiting the graph from requiring every robot to visit every vertex. The last question compares time at maximum team size with the best time available across team sizes. It is about the sequential model of Definitions 2.1–2.3. [Section 8](https://arxiv.org/pdf/2507.16622v1#page=24)

## Gap

Both position rules give a negative answer for ordinary coverage. The same graph has $M(G)=3$, $T_G(2)=6$ and $T_G(3)=7$. The general request to determine covering times and the separate completely mobile timing question are outside this settlement.

## Route

GPT Pro supplied the eight-vertex witness and the cut-vertex argument. The graph has edges $ab,bc,ca,ax,xp,xy,yq,yr$. It has unique shortest paths because the edges outside its triangle form an attached tree, and the direct edge between two triangle vertices is shorter than the two-edge detour. Consequently the two position predicates agree on this graph.

For team sizes at least three, legal slides preserve both the condition that at most one robot lies in $\{y,q,r\}$ and the condition that exactly three robots are present and $b,c$ are occupied. A visit to $y$ forces the first condition, and a visit to $x$ while it holds forces the second. All covers with at least three robots therefore have exactly three, with $b,c$ occupied throughout.

For three robots, a finite search starts at each of the six available positions of the third robot and checks every depth from zero through six. A state records the third robot's position and all visited vertices, and the successor proof includes every legal slide from a pinned configuration. The search rules out a cover in fewer than seven moves. With $b,c$ fixed, the third robot takes $a\to x\to p\to x\to y\to q\to y\to r$ in seven moves.

For two robots, six moves are necessary because a move visits at most one new vertex. Starting from $\{b,q\}$, the first robot takes $b\to c\to a\to x\to p$, and then the second takes $q\to y\to r$. These six slides cover all eight vertices.

## Falsifier

A legal cover of this graph by at least four robots, a three-robot cover in six or fewer moves, a two-robot cover in five or fewer moves, or an invalid step in either exhibited cover would contradict the corresponding certificate.

## Evidence

| Source obligation | Lean representation |
| --- | --- |
| Either position predicate must hold at every stage | `Position`, `Move`, `Run.start`, `Run.step` |
| Whole graph visited with the initial occupancy counted at time zero | `CoverAt` tests the union recorded by `Run` |
| Largest feasible team | `maximum_three` proves `IsMaximum rule graph 3` |
| Least times and attainment | `fastest_two` and `fastest_three` prove `IsFastest rule graph 2 6` and `IsFastest rule graph 3 7` |
| No universal fastest-largest property under either rule | `result : ¬ claim`, where `claim` is the disjunction of the two universal assertions |

The timing lemmas are used by the terminal Lean refutation. The formal move relation uses occupied sets. For ordinary coverage, robot labels can be carried along each legal slide without affecting the visited union, and an ordered configuration projects to its occupied set. [Issue #45367](https://github.com/the-omega-institute/trureturing/issues/45367)

## Triage

The final yes-or-no clause is refuted for both rules under the ordinary sequential-coverage interpretation. The proof gives a strict separation between the best two-robot and best largest-team times.

## ASSUMED-UNVERIFIED

The literature screen in #45367 found work on maximum team size, coverage at fixed size and reconfiguration distances. Coverage of the citing literature and global priority remain unverified. [Issue #45367](https://github.com/the-omega-institute/trureturing/issues/45367) · [Fixed-size reconfiguration](https://arxiv.org/abs/2610.24324)

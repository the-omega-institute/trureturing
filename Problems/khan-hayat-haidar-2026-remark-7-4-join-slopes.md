---
slug: khan-hayat-haidar-2026-remark-7-4-join-slopes
bibkey: khanhayathaidar2026adjacencyjoins
doi: 10.48550/arXiv.2612.29991
url: https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_scaled
---

# Remark 7.4 on the slopes for single-vertex joins

## Problem

For each $k\in\{4,5\}$, is there a constant $d_k$ such that every finite simple graph $H$ of positive order whose join has a $k$-adjacency generator satisfies
\[
\operatorname{adim}_k(K_1+H)\le \frac{k-1}{k-2}\operatorname{adim}_k(H)+d_k?
\]
Adjacency distance is $0$ for equal vertices, $1$ for adjacent vertices, and $2$ for distinct nonadjacent vertices. The paper allows disconnected graphs. The formal bounds extend to empty $H$, where both dimensions are zero. [Remark 7.4](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem4) · [Literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)

## Motivation

Theorem 7.2 gives feasible graphs whose join dimension is at least the proposed slope times the original dimension plus one, with unbounded original dimension. This fixes the least possible slope for a uniform constant intercept. [Theorem 7.2](https://arxiv.org/html/2612.29991v1#S7.Thmtheorem2)

## Gap

A uniform upper bound must account for deficient pairs involving the new vertex while retaining the old-pair guarantees.

## Route

Start from a minimum $k$-generator $S$ and let $A_x=S\setminus N_H(x)$. Old-pair distinguishers lie in $A_x\cup A_y$. The new vertex and $x$ have $1+|A_x|$ distinguishers in the lifted set. At $k=4$, any two deficiencies give disjoint sets of size two. At $k=5$, an overlap between size-three deficiencies pairs an endpoint inside $S$ with a nonadjacent endpoint outside $S$, whose addition repairs both. The disjoint sets bound the number of additions. The repair treats the lone small deficiency separately.

## Falsifier

A feasible graph with $2u>3s+4$ at $k=4$ or $3u>4s+12$ at $k=5$, where $s$ and $u$ are the original and join dimensions, would falsify the corresponding bound.

## Evidence

`adim_join_scaled` proves $2u\le3s+4$ and $3u\le4s+12$, each under its own join feasibility premise. [Blueprint](../Blueprint/D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.md)

## Triage

### What the settlement shows

- **Proved.** The constants can be taken as $d_4=2$ and $d_5=4$ by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension.adim_join_scaled`.
- **Proved.** The stronger size bound $u\le s+\max(4,1+\lfloor s/2\rfloor)$ at $k=4$ gives the uniform additive four bound through order eleven. [Least-order question](./khan-hayat-haidar-2026-remark-7-4-least-counterexample-order.md)
- **Proved.** For the feasible domain $s\ge5$, the exact excess is $s-4$ through budget seven and $1+\lfloor s/2\rfloor$ from budget eight. Consequently the optimal intercept at slope $3/2$ is $d_4=1$. The optimal $d_5$ and exact $E_5(s)$ remain open here. [Exact four-adjacency excess](./khan-hayat-haidar-2026-remark-7-4-exact-four-excess.md)

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded search remains unverified. [Literature note](../Library/GraphMetrics/khanhayathaidar2026adjacencyjoins.md)

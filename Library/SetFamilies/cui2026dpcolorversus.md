---
bibkey: cui2026dpcolorversus
authors: Ruiyi Cui, Liangxia Wan, Fengming Dong
year: 2026
title: "DP color functions versus chromatic polynomials for hypergraphs (I)"
doi: null
url: https://arxiv.org/abs/2602.06747v1
claim: "Problem 1 asks whether finite even girth forces eventual strict inequality of the DP color function below the chromatic polynomial."
strata_touched:
  - D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1
license: citation-only
triage: anchor
---

# Cui, Wan and Dong on DP color functions

## Verified locator

Problem 1 on p. 2 asks whether, for any hypergraph H of even girth, the inequality P_DP(H,k) < P(H,k) holds for every integer k above some positive integer threshold. Section 2.2 on pp. 4–5 defines the DP color function. The labels are the integers from 1 through k. [Problem 1](https://arxiv.org/pdf/2602.06747v1#page=2) · [§2.2](https://arxiv.org/pdf/2602.06747v1#page=4) · [Versioned record](https://arxiv.org/abs/2602.06747v1)

## Formal scope

Section 2.2 prints “dom(F) ⊆ V(H)”. The domain family consists of subsets of the vertex set, and the edge-deletion rule and natural cover both use the hyperedges as domains. The formalization uses the edge-domain reading dom(F) ⊆ E(H). It groups forbidden partial maps by domain. Maps on the same edge have pairwise disjoint graphs exactly when distinct maps have different labels at every vertex of their common domain. The empty family on an edge is allowed. A coloring avoids a graph exactly when its restriction to that edge differs from the corresponding map. The natural cover consists of all constant maps on each edge, and its allowed colorings are the proper colorings counted by P(H,k). [§2.2](https://arxiv.org/pdf/2602.06747v1#page=4)

The cycle definition on p. 2 uses distinct vertices and distinct edges in cyclic incidence order. The formalization takes cycle length at least two. This bound is implicit in the cycle convention used here. The displayed incidence formula alone also admits a length-one sequence whenever a vertex belongs to an edge, since the two positions then coincide. The Lean girth predicate records an attained minimum of the cycle lengths. A positive threshold over integers is represented by a positive natural N and natural k ≥ N. [p. 2](https://arxiv.org/pdf/2602.06747v1#page=2)

The witness is linear and has mixed edge sizes. It has ten vertices and seven edges. Four edges have size three, and three have size two. Its Berge girth is four. For every k ≥ 2, its DP color function equals its ordinary coloring count.

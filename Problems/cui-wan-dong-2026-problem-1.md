---
slug: cui-wan-dong-2026-problem-1
bibkey: cui2026dpcolorversus
doi: null
url: https://arxiv.org/abs/2602.06747v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial
---

# Cui–Wan–Dong Problem 1 on even girth and DP coloring

## Problem

Ruiyi Cui, Liangxia Wan and Fengming Dong ask “Is it true that for any hypergraph H, if g(H) is even, then P_DP(H,k) <∞ P(H,k)?” The question concerns finite simple hypergraphs with a nonempty vertex set and edges of size at least two. Even girth is an attained even minimum among Berge cycle lengths. The symbol <∞ quantifies over every integer k at or above a positive threshold that may depend on H. [Problem 1, p. 2](https://arxiv.org/pdf/2602.06747v1#page=2) · [Standing hypotheses, p. 3](https://arxiv.org/pdf/2602.06747v1#page=3)

## Motivation

Color counts can be organized through independent branches with boundary colors fixed. The rooted graph coloring result in the motivation GID uses this decomposition for trees. The problem here concerns a different setting, where paths share two endpoints and a hyperedge can forbid a matching of partial colorings. [Issue #44742](https://github.com/the-omega-institute/trureturing/issues/44742)

## Gap

The paper poses the universal assertion after recalling the graph result. Even girth controls the shortest Berge cycle, but it gives no bound on how many vertices the hyperedges of a path contain. The counterexample uses that freedom to change the competing contributions to the DP coloring count.

## Route

Take the paths s–u–t, s–v–t and s–w–z–t. Add a fresh vertex to each of the four edges in the first two paths. The cycle s–u–t–v–s has length four. Finite incidence checks exclude lengths two and three, using the explicit seven edge supports.

Complete each edge matching to a perfect matching by extending the partial bijections indexed by an anchor coordinate. This can only shrink the allowed set. For fixed colors at s and t, the short paths have extension counts a plus an equality indicator and the long path has b minus an equality indicator, where a = k³ − 2k and b = k² − 3k + 3. The path interiors and leaves are disjoint. Multiply the three counts and sum over terminal colors. Each row attains its minimum when the three distinguished terminal colors agree, as they do in the natural cover. Transport along the checked vertex and edge bijections identifies this minimum with P(H,k).

## Falsifier

Any valid edge-domain cover on this witness with fewer allowed colorings than the natural cover at some k ≥ 2 would invalidate the claimed equality. A Berge cycle of length two or three, or a failure of the displayed cycle to have distinct vertices, distinct edges and the required incidences, would invalidate its claimed girth.

## Evidence

The refutation is CuiWanDong.problem1_refutation of literal type ¬ CuiWanDong.problem1Claim. The two witness facts are CuiWanDong.expandedTheta_girth_four and CuiWanDong.expandedTheta_dp_eq_proper. For any positive proposed threshold N, the universal inequality fails on this H at max(N,2). The proof uses propext, Classical.choice and Quot.sound.

## Triage

The witness refutes Problem 1 under the edge-domain cover and Berge-cycle conventions. Its four size-three edges and three size-two edges put it outside the uniform case covered by Theorem 6. The girth and count theorems have unfinished four-slot registrations under §3.9. The attempted subsingleton-state interpretation fails observational dependence. Both theorems still need lawful readouts, scoped reconstruction, whole-family variation and sensitivity, and current binding evidence. The designated literal refutation uses the §3.9 result exemption. [Source note](../Library/SetFamilies/cui2026dpcolorversus.md) · [Registration gap on #44742](https://github.com/the-omega-institute/trureturing/issues/44742#issuecomment-7757475431)

Under the edge-domain reading `dom(F) ⊆ E(H)` of §2.2, take the triple `e = {s, u, l0}` in the witness. The paper’s spanning deletion retains every vertex, so `H − e` has exactly two components, the isolated `l0` and the connected remainder. Hence `c(H − e) = 2 = |e| − 1`. The Berge cycle s–u–t–v–s uses `e`, and the witness has girth four, so the shortest cycle through `e` has length `ℓ(e) = 4`. Applying Theorem 9 as printed to these witness facts would give eventual strict inequality `P_DP(H,k) < P(H,k)`, contradicting the certified equality for every `k ≥ 2`. The compiled declaration `CuiWanDong.problem1_refutation` has the literal type `¬ CuiWanDong.problem1Claim`. [Spanning deletion and §2.2, p. 4](https://arxiv.org/pdf/2602.06747v1#page=4) · [Theorem 9, p. 9](https://arxiv.org/pdf/2602.06747v1#page=9)

## ASSUMED-UNVERIFIED

The interpretation of the printed domain inclusion and the minimum cycle length are source readings. The bounded literature review covered the cited preprint, its DP-coloring predecessor and a related follow-up. Publication priority beyond that review and the historical pre-probe tier and literature record remain unverified. [Archived issue disclosure](https://github.com/the-omega-institute/trureturing/issues/44742#issuecomment-7757475431)

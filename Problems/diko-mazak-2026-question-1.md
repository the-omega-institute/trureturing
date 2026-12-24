---
slug: diko-mazak-2026-question-1
bibkey: diko2026even
doi: null
url: https://arxiv.org/abs/2611.41240v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionTwo.result
---

# Diko–Mazák Question 1

## Problem

> Does there exist a simple 2-vertex-connected 6- or 8-regular graph with an even number of edges and no ecd?

An even cycle decomposition partitions the edge set into simple cycles of even length. Issue #37895 asks for a witness at each of the two degrees. [Original question](https://arxiv.org/html/2611.41240v1#Thmconjecture1) · [Issue #37895](https://github.com/the-omega-institute/trureturing/issues/37895)

## Motivation

The question asks whether two-vertex connectivity and an even edge count suffice for an even cycle decomposition at either prescribed regular degree. Question 2 of the same paper concerns how many colors are needed when a decomposition exists. [Definitions](https://arxiv.org/html/2611.41240v1#S1) · [Question 2](https://arxiv.org/html/2611.41240v1#Thmconjecture2)

## Gap

The paper's census contains no witnesses at the tested orders. The existence question permits larger graphs. [Census and questions](https://arxiv.org/html/2611.41240v1#S4)

## Route

Use a block with one center and four gadgets at each vertex of the complete graph on five vertices. Each edge between centers is represented by one edge between terminals of the corresponding gadgets. Even cycle cuts and the two cycle edges available at each center force every projected degree to be zero or two. The two gadgets for each used terminal edge have the same internal edge parity. Their combined contribution and the contribution at the centers are even, so every nonempty projection has four edges.

## Falsifier

An even cycle decomposition of either proposed witness would invalidate its obstruction. A vertex whose deletion disconnects a witness, or a vertex of the wrong degree, would invalidate that witness.

## Evidence

The candidate declaration is `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOne.result`. Its graph candidates have 150 vertices and 450 edges in degree six, and 190 vertices and 760 edges in degree eight.

## Triage

Tier 1, with a witness sought at each prescribed degree.

### What the settlement shows

The proposed obstruction is that four-edge projections cannot partition the ten edges of the complete graph on five vertices. The two fixed degrees suffice for the question.

## ASSUMED-UNVERIFIED

Global publication priority remains unverified.

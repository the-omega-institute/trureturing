---
slug: kuang-wang-2026-problem-1-3-degree-five
bibkey: kuangwang2026rainbowdigraphs
doi: null
url: https://arxiv.org/abs/2612.02209v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.degree_five_rainbow_path
---

# Kuang–Wang Problem 1.3 at degree five

## Problem

Kuang and Wang ask whether a digraph with in-degree and out-degree d at every vertex and a proper edge-colouring using d colours always has a directed rainbow path of length d minus one. The degree-five case ranges over all nonempty finite simple loopless digraphs. Each ordered pair carries at most one arc, opposite arcs may coexist, and exactly one arc of each of the five colours enters and leaves each vertex. The path must use five distinct vertices and four actual directed arcs whose colours are pairwise distinct. [Problem 1.3, §1.1](https://arxiv.org/pdf/2612.02209v1#page=2) · [Original Problem 1.6 and directed conventions](https://arxiv.org/pdf/2503.01825v2)

## Motivation

The degree-five conclusion holds uniformly in the number of vertices. The proof reduces that unrestricted host order to a finite certificate for the incidences of four distinguished vertices. [Registered degree-five problem](https://github.com/the-omega-institute/trureturing/issues/40715)

## Gap

The finite search must cover every legal arrangement of arcs incident to the four distinguished vertices, including coincidences among their exterior endpoints. Excluding hosts up to a fixed order would leave the uniform conclusion open.

## Route

Greedily build a rainbow path of three arcs. At each of its first three extensions, the unused colours give more possible successors than there are previous vertices. In a hypothetical counterexample, the unused colours at the ends of every rainbow ordering of those four vertices force the corresponding arcs to stay within the four vertices. The checker exhausts the remaining internal tables and verifies the merge trees for admissible tables. Each path-avoiding completion would have to identify a displayed pair of exterior endpoints and induce a legal child completion. The actual host gives the endpoint map for this argument. The Mathlib digraph formulation uses the equivalence between properly coloured stars of size five and unique incoming and outgoing neighbours of each colour.

## Falsifier

A nonempty finite simple loopless digraph with five colours, exactly one incoming and one outgoing arc of each colour at every vertex, and no directed rainbow path on five distinct vertices would contradict the theorem.

## Evidence

The settling declaration is `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.kuang_wang_problem_1_3_degree_five`. The original-carrier theorem is `degree_five_rainbow_path` in the same module. The local saturation theorem uses the Lean-checked certificate `DegreeFiveChecker.all_seeds_checked` with table coverage and merge-tree soundness. The settling declaration and exact certificate theorem use `Classical.choice`, `Quot.sound` and `propext`. All 33 four-slot registrations remain open, four in `DegreeFive` and 29 in `DegreeFiveChecker`, with zero validated bindings. The checker scope includes `compatible_iff`, `legalCons_iff`, `legal_cons` and `legal_iff`. [Compiled statements](../Blueprint/D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.md) · [Checker](../Blueprint/D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker.md) · [Registration disclosure](https://github.com/the-omega-institute/trureturing/issues/40715#issuecomment-7455378687)

## Triage

The degree-five case is proved for arbitrary finite nonempty hosts. Degree six and the unrestricted higher-degree question are outside this result.

## ASSUMED-UNVERIFIED

A full forward-citation census and priority beyond the searches documented in #40715 are unverified. The Lean theorem depends on the stated graph hypotheses.

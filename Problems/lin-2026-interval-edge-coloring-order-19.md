---
slug: lin-2026-interval-edge-coloring-order-19
bibkey: lin2026takagi
doi: 10.48550/arXiv.2612.05310
url: https://arxiv.org/abs/2612.05310v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.exactOptimum19
---

# Lin’s equality question at order 19

## Problem

Yu-Chia Lin asks in §11 of *The Takagi Function and the Maximum Span of
Interval Edge-Colorings*, arXiv:2612.05310v1, printed p. 31.

> Characterizing which odd orders satisfy M(n) = W*(n) (beginning at n = 15),
> and determining the remaining non-divisible cases of Mᵣ(n), are natural
> directions for further work.

This dossier concerns the order-19 instance of the first clause,
$M(19)=W^*(19)$. The vertex set has exactly 19 elements.
Every simple graph of that order is in scope, including disconnected
graphs and isolated vertices. [Lin v1, §11](https://arxiv.org/html/2612.05310v1#S11)

## Motivation

Lin’s Theorem 1.1 and Lemma 3.6 give $W^*(19)=31$.
The frozen declaration `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Optimum19.exactOptimum19` gives the greatest natural span
with a nonempty `IntervalColoring.Coloring 19 s` as 31.

## Gap

The paper gives $M(19)\le 31$. The equality case asks for
attainment of that bound. The order-specific question was preregistered
as a finite case. [Preregistration #40703](https://github.com/the-omega-institute/trureturing/issues/40703)

## Route

Label the full vertex set by `Fin 19` and enter each edge as its
increasing endpoint pair. The carrier requires coverage of all palette
colors, properness at each endpoint and an exact interval spectrum at
each vertex. The empty spectrum represents an isolate. A checked
152-edge list attains 31. The Lean upper bound uses cut
profiles and the finite comparison table to exclude span 32.
Truncation to the first 32 colors keeps the vertex set and
excludes every larger span.

## Falsifier

A legal interval edge-coloring on 19 vertices with span greater than
31 would contradict the upper bound. Failure of any of the simple
pair, palette, properness or spectrum checks on the proposed witness
would invalidate that witness as evidence of attainment.

## Evidence

The checked witness and universal bound give the two components of
`IsGreatest` in the frozen declaration. The formal carrier admits span
zero. Positive spans have a present edge by palette coverage, and the
attained span is positive, so the greatest span agrees with Lin’s
convention, which requires an edge. The exact periodic sum from the
paper’s §1 series gives $19T(1/19)=2334/511$.
[Lin v1, §§1 and 3](https://arxiv.org/html/2612.05310v1)

## Triage

The order-19 case gives $M(19)=W^*(19)=31$.
The general classification of odd orders and the remaining
clique-restricted cases of $M_r(n)$ remain open.

## ASSUMED-UNVERIFIED

The bounded literature screen supports attribution of the published
bounds and the status of this finite case in the inspected sources.
Completeness of the literature screen is unverified.

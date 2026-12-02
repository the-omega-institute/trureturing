---
slug: fokam-souop-bitjoka-2026-odd-cycle-binary-cayley
bibkey: fokamsouopbitjoka2026isometriccayley
doi: 10.48550/arXiv.2607.07939
url: https://arxiv.org/abs/2607.07939v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.result
---

# Fokam Souop–Bitjoka Conjecture 1

## Problem

> Lemma 3 holds for every odd m; consequently k_min(C_m) = m − 1 for every odd cycle.

Lemma 3 quantifies over every nonempty proper subset X of the residues modulo odd m. It asks for a cyclic interval W with symmetric-difference cardinality strictly below both |W| and m − |W|. The dimension clause uses the shortest-walk metric and ranges over simple odd cycles of order m ≥ 3 and binary hosts with any connection set. [Conjecture 1](https://arxiv.org/html/2607.07939v1#Thmconjecture1) · [Lemma 3](https://arxiv.org/html/2607.07939v1#Thmlemma3) · [Library note](../Library/FiniteGroups/fokamsouopbitjoka2026isometriccayley.md)

## Motivation

A zero-sum relation among the edge increments of an isometric cycle embedding lets one replace an arc by a set of host steps with the same displacement. The interval inequality identifies a replacement that shortens the walk whenever the relation uses a proper nonempty set of edge indices. [Preregistration #38111](https://github.com/the-omega-institute/trureturing/issues/38111)

## Gap

Lemma 3 establishes the covering-arc case and reports verification for odd m ≤ 17. Theorem 5 gives the dimension formula wherever the interval claim holds. The open case asks for a uniform interval proof. [Lemma 3](https://arxiv.org/html/2607.07939v1#Thmlemma3) · [Theorem 5](https://arxiv.org/html/2607.07939v1#Thmtheorem5)

## Route

For m = 2d + 1 consider every length-d interval together with its complementary interval. If neither interval satisfies the inequality, the two symmetric-difference counts sum to 2d + 1 and are each at least d. Their integer bounds force twice the count of X in each length-d interval to lie between |X| − 1 and |X|. The count is thus constant. Sliding one step gives the same membership in X for residues separated by d. The shift generates the cyclic group since gcd(d, 2d + 1) = 1. This contradicts X being nonempty and proper.

In an isometric embedding, a proper nonempty relation would replace a cycle arc by a shorter host walk, since each edge step is an allowed generator and toggling a zero-sum subset preserves the sum. Hence subset sums omitting any one edge are distinct. Comparing their number with the host cardinality gives k ≥ m − 1.

In dimension m − 1, use the coordinate vectors and the all-ones vector as the successive edge steps. Label each vertex by the sum of preceding steps, starting from zero. The only nonempty relation uses every step, so the labels are distinct. The parity subset of any host walk connecting two labels must be one of the two complementary arcs. The shorter arc realizes the cycle distance.

## Falsifier

A nonempty proper subset for which every arc fails the strict cardinality bound, or an isometric binary Cayley embedding of an odd cycle in dimension below m − 1, would refute the corresponding clause.

## Evidence

The Lean theorem result proves both clauses together. The host is Mathlib's simple additive Cayley graph, and the embedding preserves its extended shortest-walk distance on every pair of cycle vertices, with finite distances on those pairs. A proof of leastness supplies both an attaining host and a universal lower bound. [Lean source](../D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaOddCycle.lean)

## Triage

Tier 1. Proved for all odd moduli and all simple odd cycles. The witness interval can be chosen with length d or d + 1 when m = 2d + 1. The dimension proof also identifies the full relation among the successive edge steps of any isometric binary Cayley embedding. The construction for the upper bound works for every cycle order at least three.

## ASSUMED-UNVERIFIED

Historical priority beyond the checked sources remains unverified. [Preregistration #38111](https://github.com/the-omega-institute/trureturing/issues/38111)

---
slug: yoshida-six-edge-target-ramsey
bibkey: yoshida2026targetramsey
doi: 10.48550/arXiv.2612.02508
url: https://arxiv.org/html/2612.02508v2#S1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetRamsey.TargetForces.ordinary
  - D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus.six_edge_target_census_iff
---

# Yoshida’s six-edge target Ramsey question

## Problem

The paragraph after Theorem 1.2 in Naoki Yoshida’s *Target Ramsey Numbers:
Smallest Counterexamples and Two-Row Ladders* asks this question.

> Part (2) leaves open whether there are six-edge counterexamples on more than five vertices.

Does there exist a finite simple graph \(G\) with no isolated vertices, exactly
six edges, and more than five vertices whose target Ramsey number differs from
its ordinary Ramsey number? Both numbers are least positive host orders for
forcing the respective structures in every red–blue coloring of the complete
host. The published scope and chain conventions are given in Section 1.
[Paper](https://arxiv.org/html/2612.02508v2#S1) ·
[Library note](../Library/EdgeLabeling/yoshida2026targetramsey.md)

## Motivation

The bowtie gives a counterexample on five vertices. The terminal link of any
target chain is an ordinary monochromatic copy, so a further counterexample
would have a strictly larger target Ramsey number.

## Gap

Theorem 1.2 establishes uniqueness of the bowtie among the five-vertex,
six-edge graphs. The question after it asks about every larger vertex order at
the same edge count. The isolate-free condition bounds the vertex order by
twelve. [Paper](https://arxiv.org/html/2612.02508v2#S1)

## Route

The isolate-free census gives 62 isomorphism classes. Each row of the threshold
table certifies a common least positive order for its representative.
Relabeling preserves both forcing predicates at every host order, so the row
for any candidate graph proves equality of its two minima.

## Falsifier

A graph in the stated scope with a certified ordinary least order and a
red–blue coloring of that complete host avoiding every target chain would
witness the existential claim. The row for that graph forces a target chain in
every coloring at its ordinary least order.

## Evidence

In `D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus/Classification`,
`classify` assigns a unique row to every candidate.
`ramsey_orders_agree` gives one natural number that is simultaneously least
in the positive-order sets defined by `OrdinaryForces` and `TargetForces`.
The hypotheses `G.support = Set.univ`, `Nat.card G.edgeSet = 6`, and
`5 < Fintype.card V` give the isolate-free, size, and order conditions.
`HasRamseyChain` implements Definition 1.1 with six successive monochromatic
links, pairwise disjoint host edge sets, ordinary subgraph embeddings between
successive abstract links, and a terminal link isomorphic to the target.
[Tracking issue](https://github.com/the-omega-institute/trureturing/issues/43919)

## Triage

Refuted. Every graph in the published scope has equal ordinary and target
Ramsey numbers.

## ASSUMED-UNVERIFIED

Priority and completeness of the literature search are unverified. The source
question and its scope are taken from the cited arXiv version.

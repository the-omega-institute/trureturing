---
slug: aceska-lort-ripperger-wilcher-six-node-three-cycles
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSixNodeThreeCycles.threeCycles_sixNode_minimum
---

# Minimum length for three directed cycles with six attachment nodes

## Problem

Question 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
asks for the least common length of directed cycles forming an ornament.
Fix three cycles of common length $L\ge3$ and exactly six distinct base
vertices meeting a cross arc. Minimize over finite oriented DDM bases with
their specified consecutive labelings. For base order $n$, the ornament uses
$n+1$ through $n+3L$ once each and the unshifted weighted sum must be oriented
with a combined DDM labeling.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10)

## Motivation

The common length determines how many distinct positive labels are available
to balance both signs of the internal weights at six attachment magnitudes.

## Gap

The paper's constructions for four cycles and the minima for three cycles at
smaller attachment counts do not give the minimum for three cycles with six
attachment vertices.
[Issue #40324](https://github.com/the-omega-institute/trureturing/issues/40324)

## Route

Six balanced classes of distinct labels require at least eighteen ornament
vertices. At $L=6$, the label sum $18n+171$ contradicts the even total required
by balance. At $n=7$, a table of the consecutive labels supplies three
heptagons with balanced sign sides and exactly six magnitudes.

## Falsifier

A feasible attachment with $L<7$, or an oriented order-seven DDM base with a
specified consecutive labeling that admits no such heptagons, would
contradict the theorem.

## Evidence

The graph correspondence transfers the same heptagon labeling to each base
of order seven. On the edgeless base, the twenty-one cycle arcs and
twenty-one cross arcs give weight zero at all twenty-eight vertices.
[Lean proof](../D5/S3/Combinatorics/EdgeLabeling/DDMOGSixNodeThreeCycles.lean)

## Triage

The attained minimum common length is seven.

## ASSUMED-UNVERIFIED

Coverage beyond the versioned preprint and repository search is unverified.

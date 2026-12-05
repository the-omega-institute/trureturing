---
slug: aceska-lort-ripperger-wilcher-five-node-five-cycles
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeThreeCycles.threeCycles_fourNode_minimum
---

# Minimum length for five directed cycles with five attachment nodes

## Problem

Question 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1,
asks

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $p=s=5$. The minimum ranges over common lengths $L\ge3$ and all finite
oriented DDM bases with their specified consecutive DDM labelings. For base
order $n$, label the five disjoint directed cycles bijectively by $n+1$
through $n+5L$. The weighted sum at shift zero retains both internal arc sets
and labelings. Its combined labeling must be DDM, and exactly five distinct
base vertices must meet a cross arc.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Issue #40185](https://github.com/the-omega-institute/trureturing/issues/40185)

## Motivation

The minimum measures the common cycle length needed to balance signed label
sums at five distinct base vertices when the ornament has five components.

## Gap

Theorem 1.6 and Table 1 of the preprint concern four directed cycles.
The related three-cycle, four-attachment result concerns different values
of both parameters.
[Preprint](https://arxiv.org/html/2611.10196v1) ·
[Three-cycle case](https://github.com/the-omega-institute/trureturing/pull/40144)

## Route

The graph correspondence identifies the five attachment vertices with the
five distinct positive magnitudes of internal cycle weights. Each lies in
$1$ through $n$, giving $n\ge5$. At each magnitude the positive and negative
sides have equal sums and use distinct positive labels, so the class has at
least three vertices. Five triangles supply fifteen vertices, forcing five
triples. In each triple the singleton-side label equals the sum of the other
two. The five singleton labels are distinct and their sum is at most
$5n+65$, using the five largest offsets. The total label sum would then obey
$15n+120\le 2(5n+65)$, which contradicts $n\ge5$.

## Falsifier

A feasible attachment with $n<5$ or $L<4$, or a labeled oriented DDM base of
order at least five without a feasible attachment of five squares,
contradicts the theorem.

## Evidence

The Lean result is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFiveCycles.fiveCycles_fiveNode_minimum`.

Use the cyclic offset rows $(1,2,5,4)$, $(3,8,7,6)$, $(9,10,14,13)$,
$(11,15,16,12)$, and $(17,19,18,20)$, adding $n$ to each offset.
The rows use $1$ through $20$ exactly once. For magnitudes $1$ through $5$,
each sign side contains two vertices and the common offset sums are
$37,8,25,10,25$, respectively. Adding $n$ adds $2n$ to each side.
A cycle vertex of positive internal weight sends an arc to the base vertex
labeled by its magnitude. A cycle vertex of negative internal weight
receives an arc from that base vertex. On the edgeless base labeled $1$
through $5$, these rows with $n=5$ give an explicit 25-vertex join with
20 cycle arcs, 20 cross arcs, and zero weight at every vertex.

## Triage

### What the settlement shows

The attained minimum is $L=4$. Every feasible attachment has $n\ge5$.
The same offsets attain length four on every labeled finite oriented DDM
base of order at least five.

## ASSUMED-UNVERIFIED

Priority beyond the preprint and related sources cited in issue #40185 is
unverified.

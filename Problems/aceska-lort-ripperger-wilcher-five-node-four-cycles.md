---
slug: aceska-lort-ripperger-wilcher-five-node-four-cycles
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles.fourCycles_fiveNode_minimum
---

# Minimum length for four directed cycles with five attachment nodes

## Problem

Question 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1,
asks

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $p=4$ and $s=5$. The minimum ranges over common lengths $L\ge3$ and all
finite oriented DDM bases with their specified consecutive DDM labelings.
For base order $n$, label the four disjoint directed cycles bijectively by
$n+1$ through $n+4L$. The weighted sum at shift zero retains both internal
arc sets and labelings. The joined graph must be oriented and the combined
labeling must be DDM, with exactly five distinct base vertices meeting a
cross arc.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Issue #40249](https://github.com/the-omega-institute/trureturing/issues/40249)

## Motivation

The minimum measures the common cycle length needed to balance signed label
sums at five distinct base vertices when the ornament has four components.

## Gap

Theorem 1.6 and Table 1 give a construction for $7\le L\le n+3$ with four
cycles and five attachment nodes. Corollary 2.9 settles the four-attachment
case. The earlier construction in Theorem 2.1 and Table 1 of arXiv:2606.16001v3
also gives the range $7\le L\le n+3$ for five attachment nodes.
[Primary preprint](https://arxiv.org/html/2611.10196v1) ·
[Earlier preprint](https://arxiv.org/html/2606.16001v3#S2.Thmtheorem1)

## Route

The graph correspondence identifies the five attachment vertices with the
five distinct magnitudes of nonzero internal cycle weights, each in $1$
through $n$. At each magnitude the positive and negative sides have equal
label sums. A class must contain both signs because its labels are positive,
and a class of size two would require equal labels at distinct vertices.
Thus five balanced classes require at least fifteen vertices, ruling out
four triangles.

Moving to the opposite position in a directed square swaps predecessor and
successor, reversing the internal weight. Across four squares this
involution bijects the two sign sides at each magnitude, so every class
has even size. Each class must therefore contain at least four vertices,
and sixteen vertices cannot supply the five classes.

## Falsifier

A feasible attachment with $n<5$ or $L<5$, or a labeled finite oriented DDM
base of order at least five without a feasible attachment of four pentagons,
contradicts the theorem.

## Evidence

The Lean result is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFourCycles.fourCycles_fiveNode_minimum`.

Use the cyclic offset rows $(1,3,2,6,4)$, $(5,10,9,8,14)$,
$(7,13,12,11,16)$, and $(15,19,18,20,17)$, adding $n$ to each offset.
The rows use $1$ through $20$ exactly once. At each magnitude from $1$ to $5$,
each sign side contains two vertices and has offset sum $21$. Adding $n$
increases both sums by $2n$. A cycle vertex of positive internal weight
sends an arc to the base vertex labeled by its magnitude. A cycle vertex
of negative internal weight receives an arc from that vertex. On the
edgeless base labeled $1$ through $5$, these rows give a 25-vertex join with
20 cycle arcs, 20 cross arcs, and zero weight at every vertex.

## Triage

### What the settlement shows

The attained minimum is $L=5$. Every feasible attachment has $n\ge5$.
The four pentagons with the stated offsets attain this length for every
labeled finite oriented DDM base of order at least five.

## ASSUMED-UNVERIFIED

Priority beyond the preprints and related sources cited in issue #40249 is
unverified.

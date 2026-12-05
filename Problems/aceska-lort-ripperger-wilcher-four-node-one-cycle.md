---
slug: aceska-lort-ripperger-wilcher-four-node-one-cycle
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum
---

# Minimum length for one directed cycle with four attachment nodes

## Problem

Question 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1,
asks

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $p=1$ and $s=4$. The minimum ranges over lengths $L\ge3$ and all finite
oriented DDM bases with specified consecutive DDM labelings. For base order $n$,
label the disjoint directed cycle bijectively by $n+1$ through $n+L$. The
weighted sum at shift zero retains both internal arc sets and both labelings.
Its combined labeling must be DDM, and exactly four distinct base vertices
must meet a cross arc.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Issue #40151](https://github.com/the-omega-institute/trureturing/issues/40151)

## Motivation

The minimum measures the number of vertices a single directed cycle needs
to balance the signed label sums at four distinct base vertices.

## Gap

Theorem 2.4 treats one cycle with two attachment nodes. Corollary 2.9 gives
the minimum for four cycles with four attachment nodes. The two-cycle and
three-cycle four-attachment results treat other values of $p$.
[Preprint](https://arxiv.org/html/2611.10196v1) ·
[Two-cycle case](https://github.com/the-omega-institute/trureturing/pull/40118) ·
[Three-cycle case](https://github.com/the-omega-institute/trureturing/pull/40144)

## Route

The predecessor label minus the successor label is the internal weight of a
cycle vertex. It is nonzero and specifies the direction of the cross arc and
the label of its base endpoint. The four distinct magnitudes lie in $1$
through $n$, and their positive and negative label sums agree. Each magnitude
class needs at least three vertices. At length twelve every class would be a
triple, which is ruled out by the balanced-partition obstruction. Length
fourteen has odd total label sum. At length thirteen the class sizes and
parity force $n=5$. At length fifteen parity and the zero sum of internal
cycle weights narrow the base orders to $4,6,8$.

Every feasible labeling at one of these orders gives a balanced cover of
the offsets and an assignment of distinct signed magnitudes. The trace
starts at offset one, tries each possible successor, and follows consecutive
vertices along an open path. The next offset equals the predecessor offset
minus the current vertex's weight and must be unused. Lean proves that the
search includes every feasible labeling and that no candidate succeeds at
length thirteen or fifteen.

## Falsifier

A feasible attachment at length below sixteen or at base order below four
contradicts the lower bound. An oriented labeled DDM base of order four
without a length-sixteen attachment contradicts the attainment clause.

## Evidence

The Lean result is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle/Minimum.oneCycle_fourNode_minimum`.

At order four, the cyclic offsets are
$(1,14,2,15,5,12,4,16,6,13,8,11,7,9,3,10)$. Add four to each offset.
The magnitudes are $1,2,3,4$, and the sums on each sign side are
$31,37,19,13$, respectively. A positive internal weight sends an arc to the
base vertex labeled by its magnitude. A negative weight receives an arc
from that vertex. In particular, the edgeless base labeled by $1$ through
$4$ attains the minimum.

## Triage

### What the settlement shows

The attained minimum is $L=16$, and every feasible attachment has $n\ge4$.
The same offsets attain length sixteen on every finite oriented DDM base
of order four with its specified labeling.

## ASSUMED-UNVERIFIED

Priority beyond the preprint and related sources cited in issue #40151 is
unverified.

---
slug: aceska-lort-ripperger-wilcher-five-node-three-cycles
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum
---

# Minimum length for three directed cycles with five attachment nodes

## Problem

Question 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1,
asks

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $p=3$ and $s=5$. The minimum ranges over common lengths $L\ge3$ and all
finite oriented DDM bases with their specified consecutive DDM labelings.
For base order $n$, label the three disjoint directed cycles bijectively by
$n+1$ through $n+3L$. The weighted sum at shift zero retains both internal
arc sets and labelings. The joined graph must be oriented and the combined
labeling must be DDM, with exactly five distinct base vertices meeting a
cross arc.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Issue #40322](https://github.com/the-omega-institute/trureturing/issues/40322)

## Motivation

The minimum measures the common length needed for three cycles to balance
signed label sums at five distinct base vertices.

## Gap

Question 1.10 asks for the general minimum. The literature and repository
search recorded in issue #40322 found no settlement at three cycles and
five attachment nodes.

## Route

The graph correspondence identifies five attachment vertices with five
distinct positive internal-weight magnitudes in $1$ through $n$, hence
$n\ge5$. Each balanced class has at least three labels, giving $3L\ge15$.
At $L=5$, the fifteen-label obstruction excludes all such bases. At $L=6$,
the total label sum $18n+171$ is odd, contradicting balance.

## Falsifier

A feasible attachment with $L<7$ contradicts the lower bound. Failure of
the stated construction to satisfy the weighted-sum conditions would
invalidate the attainment argument.

## Evidence

The Lean result is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeThreeCycles.threeCycles_fiveNode_minimum`.

On the edgeless base of order five, use the cyclic label rows
$(6,7,9,12,11,8,10)$, $(13,25,14,21,16,18,20)$, and
$(15,26,19,22,24,17,23)$. The sign-side label sums at magnitudes
$1,2,3,4,5$ are respectively $25,33,22,44,44$ on each side.
The weighted join has 26 vertices, 21 cycle arcs, 21 cross arcs,
and zero weight at every vertex.

## Triage

### What the settlement shows

The minimum is $L=7$, attained on the edgeless base of order five.

The same table gives an attachment to every consecutively DDM-labeled
oriented base of order five by the weighted join correspondence, whose
cycle-labeling condition depends on the base only through its order.
[Weighted join correspondence](../D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/WeightedSum.lean#L434)

The larger-base transfer stated after Definition 1.5 fails for this
ornament. At $L=7$, the $21$ consecutive ornament labels sum to
$\sum_{j=1}^{21}(n+j)=21n+231$. Every feasible attachment has nonzero
internal weights and equal label sums on the two sign sides of each
magnitude class, so `even_label_sum_of_balanced` requires this total to
be even. This excludes every even base order. The consecutively labeled
edgeless base of order six contains all five attachment labels $1,\dots,5$,
yet the required ornament labels $7,\dots,27$ sum to $357$.
[Transfer paragraph after Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.SS1.p7.1) ·
[`even_label_sum_of_balanced`](../D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification.lean#L28)

Existence at larger odd base orders remains unverified here. Shifting
every entry of the same three rows by $t=n-5$ preserves each internal
weight, since it is a difference of neighboring labels. In the
magnitude-one class the side with labels $8$ and $17$ gains $2t$, and the
side with label $25$ gains $t$. Their difference becomes $t=n-5$.

## ASSUMED-UNVERIFIED

Priority beyond the literature search documented in issue #40322 remains
unverified.

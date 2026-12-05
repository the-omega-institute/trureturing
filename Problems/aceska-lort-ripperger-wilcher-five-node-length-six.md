---
slug: aceska-lort-ripperger-wilcher-five-node-length-six
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeSixCycleCounts.fiveNode_sixCycle_minimum_count
---

# Minimum count of directed six-cycles with five attachment vertices

## Problem

Question 1.9 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1,
asks

> Given integers $L\geq 3$ and $s\geq 1$, what is the minimal $p$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Fix $L=6$ and $s=5$. The base ranges over finite oriented difference
distance magic graphs with specified bijective labelings by $1,\dots,n$.
Label the $p$ vertex-disjoint directed six-cycles bijectively by
$n+1,\dots,n+6p$. The weighted sum at shift zero must be defined,
retain both internal arc sets and labelings, and yield an oriented graph
with a difference distance magic labeling. Exactly five distinct base
vertices must meet cross arcs.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.9](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9) ·
[Issue #40400](https://github.com/the-omega-institute/trureturing/issues/40400)

## Motivation

The minimum measures how many six-cycles are needed to balance the
incoming and outgoing labels at five distinct attachment vertices.

## Gap

Question 1.9 asks for the minimum at general $L$ and $s$. The versioned
preprint and repository search cited in issue #40400 found no settlement
for $L=6$ and $s=5$.

## Route

The weighted-sum correspondence gives five positive internal-weight
magnitudes, one for each attachment vertex. At each magnitude the positive
and negative label sums agree. The labels are positive and distinct, so
each class contains at least three labels and $6p\ge15$. At $p=3$ the
eighteen labels sum to $18n+171$, which is odd. Balance forces this sum to
be even, hence $p\ge4$.

## Falsifier

A feasible attachment with fewer than four six-cycles contradicts the
lower bound. Failure of the four stated cyclic rows to yield the specified
weighted sum would invalidate the attainment argument.

## Evidence

The exact Lean statement is `IsLeast (fiveNodeCycleCounts 6) 4`, proved by
`D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeSixCycleCounts.fiveNode_sixCycle_minimum_count`.

Take the edgeless base labeled $1,\dots,5$ and the cyclic label rows
$(6,8,11,9,7,13)$, $(24,28,27,29,25,26)$, $(10,12,14,17,15,16)$, and
$(18,20,19,23,21,22)$. The predecessor label minus the successor label
gives the internal weight. At magnitudes $1$ through $5$ the sums on
each sign side are $75,47,47,19,22$, respectively. The join has $29$
vertices, $24$ cycle arcs and $24$ cross arcs. It uses all five attachment
vertices and every joined weight is zero.

## Triage

### What the settlement shows

The attained minimum is $p=4$. Every feasible base has order at least
five because its attachment vertices are distinct. For every base of
order $n\ge5$ satisfying the stated orientation and labeling conditions,
add $t=n-5$ to each ornament label while keeping the join at shift zero.
The internal weights, being differences, are preserved. The positive
and negative classes each have four labels at magnitude one and two
labels at each magnitude from two through five. Thus the two sums at
magnitude one both increase by $4t$, and the two sums at each of the
other magnitudes both increase by $2t$. This proves that these rows give
an attachment on every such base of order at least five.
[Weighted-sum correspondence](../D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/WeightedSum.lean#L434)

## ASSUMED-UNVERIFIED

Priority beyond the versioned preprint and repository search cited in
issue #40400 remains unverified.

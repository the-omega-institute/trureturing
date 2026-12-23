---
slug: aceska-lort-ripperger-wilcher-four-node-two-cycles
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOrnaments.twoCycles_fourNode_minimum
---

# Minimum length for two directed cycles with four attachment nodes

## Problem

Question 1.10 of Aceska, Lort, Ripperger and Wilcher asks:

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $p=2$ and $s=4$. Fix any finite oriented DDM base and its DDM labeling.
Use the unshifted weighted sum of Definitions 1.4 and 1.5, with cycle labels
$n+1$ through $n+2L$ for a base of order $n$.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Preregistration #40063](https://github.com/the-omega-institute/trureturing/issues/40063)

## Motivation

The minimum measures the common cycle length needed for balance at four
distinct base vertices under consecutive labeling.

## Gap

Corollary 2.9 gives minimum length four for the four-cycle, four-attachment
case. Theorem 2.1 constructs two-cycle ornaments with three attachment nodes,
and Example 2.2 uses two attachment nodes. The two-cycle minimum at four
attachments is the case settled here.
[Corollary 2.9](https://arxiv.org/html/2611.10196v1#S2.Thmtheorem9) ·
[Theorem 2.1](https://arxiv.org/html/2611.10196v1#S2.Thmtheorem1) ·
[Example 2.2](https://arxiv.org/html/2611.10196v1#S2.Thmtheorem2)

## Route

The graph correspondence identifies the attachment vertices with the four
realized magnitudes of predecessor-minus-successor weights. These magnitudes
are positive labels at most $n$. Balance partitions the cycle vertices into
groups of at least three, giving $L\ge6$. If $L=6$, the four singleton-side
labels sum to $6n+39$. Each is at most $n+12$, which forces $n=4$. Their
distinctness then bounds their sum by $61$, below the required $63$.
If $L=7$, the odd total label sum $14n+105$ contradicts balance.

## Falsifier

A feasible pair with $L<8$ or $n<4$, or an oriented DDM base and labeling
of order at least four that admit no octagon pair, contradicts the theorem.

## Evidence

The Lean proof checks the octagon offsets $(1,8,3,6,2,7,5,4)$ and
$(12,13,15,10,14,11,16,9)$. At magnitudes $1,2,3,4$ both signs have two
vertices and their offset sums are $16,19,20,13$, respectively. Translation
by $n$ preserves these equalities and the internal weights. The weighted-sum
correspondence realizes the octagons on each fixed DDM base of order at least
four with actual attachment labels $1,2,3,4$.

The escape audit has a compiled dependent-family attempt and an unresolved
source binding. [Issue #40114](https://github.com/the-omega-institute/trureturing/issues/40114)

## Triage

The minimum is eight on every fixed finite oriented DDM base of order at
least four. Orders below four admit no such ornament.

## ASSUMED-UNVERIFIED

Priority beyond the preprint and the related sources cited in the
preregistration is unverified.

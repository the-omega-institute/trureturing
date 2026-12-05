---
slug: aceska-lort-ripperger-wilcher-five-node-six-or-more
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies.fiveNode_minimum_lengths_ge_six
---

# Minimum length for five-node ornaments with six or more cycles

## Problem

Question 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1,
asks

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $s=5$ and $p\ge6$. The minimum ranges over common lengths $L\ge3$, all
finite oriented DDM bases of order $n$ with a specified consecutive DDM labeling,
and all bijections of the cycle vertices onto $n+1,\ldots,n+pL$. The unshifted
weighted sum must admit the combined DDM labeling and attach at exactly five
distinct base vertices.
[Definitions 1.4 and 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Issue #40246](https://github.com/the-omega-institute/trureturing/issues/40246)

## Motivation

The common length governs how many consecutive labels are available to balance
both signs of the internal cycle weights at five distinct base vertices.

## Gap

The preprint's Theorem 1.6 and Table 1 concern four cycles. The five-cycle case
with five attachments is covered by the separate five-cycle theorem.
[Preprint](https://arxiv.org/html/2611.10196v1) ·
[Five-cycle case](aceska-lort-ripperger-wilcher-five-node-five-cycles.md)

## Route

Balance at each attachment magnitude forces the sum of all cycle labels to be
even. When $p\equiv2\pmod4$, the sum of $3p$ consecutive labels is odd at every
base order. A five-square seed extends by one square at a time, and the seven-,
eight-, and nine-triangle seeds extend by four triangles at a time. The appended
blocks have equal counts and offset sums on the two sign sides at each magnitude.
Translation therefore preserves balance, and the five seed magnitudes remain the
full support.

## Falsifier

A triangular five-node ornament with $p\equiv2\pmod4$ would contradict the lower
bound. A labeled oriented DDM base at any claimed attaining order without the
corresponding square or triangle ornament would contradict the upper bound.

## Evidence

The proof uses the cycle-labeling correspondence to transport the balanced rows
to every labeled oriented DDM base at the stated orders. Edgeless bases of orders
five, seven, and six supply witnesses to feasibility.
[Lean classification](../D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeFamilies.lean)

## Triage

For $p\ge6$ the minimum is four when $p\equiv2\pmod4$ and three otherwise.
For residues zero and two the minimum is attained at every base order at least
five. For residue three it is attained at order seven, and for residue one at
order six.

## ASSUMED-UNVERIFIED

Priority beyond the preprint and the repository sources cited in issue #40246
is unverified.

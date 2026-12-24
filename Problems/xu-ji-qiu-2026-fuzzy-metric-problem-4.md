---
slug: xu-ji-qiu-2026-fuzzy-metric-problem-4
bibkey: xujiqiu2026fuzzycontractions
doi: null
url: https://arxiv.org/abs/2609.03372v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2
---

# Strict fuzzy contractivity in a non-strong space

## Problem

Fengshuo Xu, Haitao Ji and Dong Qiu, *On fuzzy contractions in fuzzy metric
spaces*, arXiv:2609.03372v1, §4, p. 8, Problem 4 asks the following.

> Is the non-Archimedean condition a necessary structural requirement for the statement that strictly fuzzy ψ-contractive implies Cauchy to hold in a GV-fuzzy metric space? That is, does there exist a non-strong GV-fuzzy metric space in which every strictly fuzzy ψ-contractive sequence is nevertheless Cauchy?

[Problem 4](https://arxiv.org/html/2609.03372v1#S4.p6.1)

## Motivation

The question tests necessity of the same-time triangle for a universal
sequence implication in a single fuzzy metric space.

## Route

Use the three-point space with similarity t/(t+(i−j)²) at positive times.
Weighted Cauchy–Schwarz gives the triangle for product, which bounds
Łukasiewicz on the unit square. The triple (0,1,2) violates the respective
same-time bounds at times 1 and 3. The three available similarities at
time 1 force any strictly fuzzy-contractive sequence to be constant from
index 2, uniformly in the admissible control.

## Falsifier

A failure of either variable-time triangle for positive real times, or
an admissible all-pairs contractive sequence with two different points
at indices at least 2, would refute the construction.

## Evidence

`problem4` gives the two GV certificates, two failures of strongness and
the universal tail result. `GV`, `Strong`, `StrictlyContractive` and
`IsCauchy` implement Definitions 2.1, 2.3, 2.5 and 2.6, respectively.
[Definitions](https://arxiv.org/html/2609.03372v1#S2)

The tier-one target was preregistered in [issue #45541](https://github.com/the-omega-institute/trureturing/issues/45541).

## Gap

The existential question is settled for both named operations. The conclusion
concerns Cauchyness within the constructed space.

## Triage

The source poses the exact question. Its Theorem 3.6 exhibits different
behavior in a non-strong space. The searches in the preregistration
located related property NC and fixed-point results. [Property NC](https://arxiv.org/html/2104.09155v1#S7)
[Fixed-point antecedent](https://arxiv.org/pdf/1410.5748v3)

## ASSUMED-UNVERIFIED

Journal publication and priority beyond the sources screened in the
preregistration remain unverified.

---
slug: deaett-furst-hutchens-mitchell-full-spark-minimum-rank
bibkey: deaett2026matroid
doi: 10.48550/arXiv.2611.01102
url: https://arxiv.org/abs/2611.01102v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.minimum_rank_eq
---

# Minimum rank of a full-spark graph matrix

## Problem

Section 6 asks for “a closed formula for nfsr(G), the minimum rank of such a
matrix that is merely combinatorially symmetric.” The off-diagonal support is
exactly the graph adjacency relation. The diagonal is arbitrary. Full spark
means every set of columns of size equal to the rank is linearly independent.
[Primary source](https://arxiv.org/html/2611.01102v1#S6.p19)

## Motivation

Uniform column matroids give the full-spark condition. The rank formula
computes the smallest rank attainable by a full-spark matrix with the
prescribed support and applies over every infinite field.

## Gap

The formula for symmetric matrices cited in Section 6 leaves the corresponding
combinatorially symmetric parameter to be determined. The question and the
closed-neighborhood criterion are specified together in the research issue.
[Issue #36225](https://github.com/the-omega-institute/trureturing/issues/36225)

## Route

Write \(n\) for the vertex count. In a graph with an edge, let \(k_*\) be the
largest natural number at most each vertex degree such that
\[
\sum_{i=1}^{t} \bigl(|N[B_i]|-|B_i|\bigr) \ge k_*(t-1)
\]
for all families of \(t\ge2\) pairwise disjoint nonempty vertex sets. Then the
attained minimum rank is \(n-k_*\). An edgeless graph has minimum rank zero.
For a positive rank \(r\le n\), the same degree and block criteria at
\(k=n-r\) characterize existence. The block inequalities give \(r\) selected
rows by assigning unselected vertices to disjoint maximal tight row sets.
Hall matchings certify the symbolic minors of the selected matrix. Polynomial
nonvanishing realizes the minors jointly, and finite avoidance supplies the
other rows inside the same row space. Projection and rank–nullity give the
reverse direction.

## Falsifier

A feasible positive rank violating a degree or block inequality, or a choice
of positive rank satisfying the inequalities without a corresponding
full-spark matrix, would contradict the exact feasibility criterion.

## Evidence

The rank equality and its attainment are expressed by
`D5.FullSpark.minimum_rank_eq`. The positive-rank equivalence is
`D5.FullSpark.exists_full_spark_iff`, and the disjoint-block criterion is
`D5.FullSpark.block_inequalities_iff_admissible_rows`.
[Lean source](../D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.lean)

## Triage

Tier 1. Theorem over infinite fields.

### What the settlement shows

- **Proof mechanism (Lean-checked).** Maximal tight row sets are pairwise
  disjoint. Absorbing unselected vertices whose neighborhoods are contained
  in those of the tight sets turns the block inequalities into a bound on
  the total number of unselected vertices. The resulting row set satisfies
  Hall's condition in every rank-sized column restriction. A matching
  certifies a nonzero symbolic determinant for each restriction. One
  simultaneous nonvanishing evaluation gives the selected rows, and finite
  avoidance inside their span supplies all remaining rows. In the reverse
  direction, projection and rank–nullity bound the common zero coordinates
  of independent rows.
  [Block criterion](../D5/S3/Combinatorics/Graph/FullSpark/BlockCriterion.lean) ·
  [Pattern realization](../D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.lean)
- **Field scope (Lean-checked).** The attained minimum holds for every
  infinite field, including the real field of the source. The positive-rank
  construction uses infinitude for simultaneous polynomial nonvanishing and
  for avoidance of finitely many proper coordinate kernels. The analogous
  finite-field formula remains open here.
  [Minimum rank](../D5/S3/Combinatorics/Graph/FullSpark/MinimumRank.lean) ·
  [Pattern realization](../D5/S3/Combinatorics/Graph/FullSpark/PatternRealization.lean)
- **Isolated vertex (Lean-checked consequence).** If the graph has an edge
  and an isolated vertex, the degree bound at the isolate forces every
  admissible nullity to be zero. The least feasible rank is the vertex
  count, and every feasible matrix has that rank by the general rank bound.
  An anonymous application of `minimum_rank_eq` checked the equality and
  leastness with `lake env lean --stdin`.
- **Two copies of \(K_4\) sharing a vertex (Lean-checked example).** Label the
  shared vertex \(0\) and the two outer triples \(\{1,2,3\}\) and \(\{4,5,6\}\).
  Each triple has closed-neighborhood size four, so the two-block
  inequality gives \(k\le 2\). The degree bound holds at \(k=2\), and
  \(I=\{0,1,2,4,5\}\) meets the neighborhood surplus on every nonempty subset.
  A subset containing \(0\) or meeting both sides has all seven vertices
  in its closed neighborhood. Every other subset has size at most two
  and closed-neighborhood size four. The checked example uses `decide` on
  the powerset of \(I\) and on the block boundary sum, then applies
  `block_inequalities_iff_admissible_rows` and `minimum_rank_eq` with
  `lake env lean --stdin`. It gives \(k_*=2\) and attained rank five over
  every infinite field, recovering the value computed in Section 6.
  [Source example](https://arxiv.org/html/2611.01102v1#S6.Thmthm11)

## ASSUMED-UNVERIFIED

The bounded literature search leaves publication priority and the absence of
an independent settlement unverified.
[Issue #36225](https://github.com/the-omega-institute/trureturing/issues/36225)

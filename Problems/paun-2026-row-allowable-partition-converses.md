---
slug: paun-2026-row-allowable-partition-converses
bibkey: paun2026gplusmethod
doi: 10.48550/arXiv.2611.41266
url: https://arxiv.org/abs/2611.41266v1
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Matrix/StochasticGeneratorSetRefutation.result
---

# Row-allowable partition converses

## Problem

In *G⁺ Method and Černý Conjecture*, Remark 1.22, printed and PDF p. 13,
Udrea Păun asks whether row allowability of every factor makes the
partition conditions of Theorems 1.20 and 1.21 necessary.

The converse of Theorem 1.20 would take any chain of at least two compatible
nonnegative real matrices of positive dimensions, with a positive entry in
each row of each factor. For prescribed endpoint partitions, suppose that
the product is bracketed-positive. That means every output block admits an
input block in which each row has positive sum over the output block. The
converse would give a partition of every intermediate index set such that
all factors satisfy this same condition across consecutive partitions.

The converse of Theorem 1.21 prescribes the one-block row partition and the
singleton column partition and assumes an entrywise positive product.
[Versioned PDF](https://arxiv.org/pdf/2611.41266v1#page=13)

## Motivation

Remark 1.22 gives a counterexample when one factor has a zero row. Theorem
1.6 uses chains of nonempty subsets, which can omit an intermediate index.
A partition must cover the entire index set. The related stochastic-matrix
generator problem concerns a separate obstruction to finite stochastic
factorizations.

## Gap

The cited predecessor supplies the forward implications in Theorems 2.15
and 2.17. The literature and repository searches for the row-allowable
converses are bounded to the sources identified in the issue.
[Predecessor](https://arxiv.org/pdf/2304.05227v1#page=8)
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/37479)

## Route

Take two real row-stochastic matrices. The first has both rows equal to
`(1, 0)`. The second has rows `(1/2, 1/2)` and `(1, 0)`. Every
entry of their product is `1/2`.

If the first factor is bracketed-positive, every intermediate block
contains the first index. Pairwise disjointness forces one block and
coverage puts the second row in it. Its sum over the second singleton
output column is zero for the second factor. This rules out every
intermediate partition. The same endpoints and factors also give the
general refutation, since entrywise positivity yields bracketed positivity
at those endpoints.

## Falsifier

A valid intermediate partition for these matrices, or a failure of either
matrix to be row-stochastic or of the product to be entrywise positive,
would invalidate the counterexample.

## Evidence

`PaunFixedEndpointConverseRefutation.result` and
`PaunPartitionConverseRefutation.result` in D5/S3/LinearAlgebra/Matrix
prove the literal negations of the two necessity statements. The Lean
proof checks the two-factor specialization
of the arbitrary compatible chain and the implication from entrywise to
bracketed positivity at the prescribed endpoints.

## Triage

Both necessity statements are refuted by the same certified instance.

## ASSUMED-UNVERIFIED

Comprehensive publication priority remains unverified beyond the bounded
literature and repository searches linked above.

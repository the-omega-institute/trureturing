---
slug: geraci-kunin-seceleanu-2026-boolean-rank-c73
bibkey: geraci2026adjoints
doi: 10.48550/arXiv.2603.10837
url: https://arxiv.org/abs/2603.10837v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Hypercube/PrescribedRankAntichain
---

# Boolean rank and non-simple column redundancy

## Problem

Conjecture 7.3 asks whether every finite binary matrix C satisfies
brank(C) = brank(ρ(C)) + ℓ, where ℓ counts the non-simple redundant
columns of C before reduction. Boolean rank is the least width of
an exact factorization using OR and AND. A redundant column is the
entrywise conjunction of a subset of other indexed columns. Its
redundancy is simple if the subset can be empty or a singleton.
The empty conjunction is the all-ones column.

The reduction ρ first deletes all zero columns, then deletes one
currently redundant column at a time until the surviving columns
are nonzero and irredundant. A column projection enumerates those
survivors. [Source p. 6](https://arxiv.org/pdf/2603.10837v1#page=6) · [Source p. 23](https://arxiv.org/pdf/2603.10837v1#page=23)

## Motivation

Lemmas 6.2 and 6.4 bound the rank difference between zero and the number
of redundant columns. The conjecture would determine the exact difference
from the number of non-simple redundancies. The frozen prescribed-rank
antichain module gives a related use of incomparable finite subsets. Here
the incomparable sets are column supports and constrain factorization width.
[Rank bounds](https://arxiv.org/pdf/2603.10837v1#page=20)

## Gap

Example 6.1 attains an increment of one with one non-simple redundancy.
The displayed conjecture would require an increment of one whenever the
original matrix has that count. The bounded literature search is recorded
with the source note and preregistration.
[Preregistration #44938](https://github.com/the-omega-institute/trureturing/issues/44938)

## Route

Use the matrix with rows (1,1,0,1), (1,0,1,0), and (0,1,1,0).
The only redundant column is the fourth, with support equal to the
intersection of the first two. All columns are nonzero. The fourth
support is neither full nor repeated, so the non-simple count is one.
The reduction keeps columns 1, 2 and 3.

The surviving supports are {1,2}, {1,3}, and {2,3} in one-based row
indices. Two supports generate at most two pairwise incomparable unions.
This rules out width two for the reduction and, by restriction, for the
original matrix. Zero padding rules out smaller widths. The three-row
identity factorization gives width three for both matrices.

## Falsifier

Test the source equality on this matrix. Its predicted right-hand side
is four and the left-hand side is three. A width-two factorization, a
different terminal set of original columns, or a missing source hypothesis
that excluded the witness would defeat this route.

## Evidence

The exact Lean claim ranges over every finite binary shape and each
embedding enumerating a terminal reduction. The finite witness checks
both exact ranks, the deletion and the original-column redundancy count.
Its three rows are distinct before and after reduction. The witness matrix
is obtained by selecting and transposing rows of the matrix V′ in
Example 5.3. [Antecedent](https://arxiv.org/pdf/2603.10837v1#page=12)

## Triage

Theorem. A single finite witness suffices to test the universal
equality in the displayed conjecture.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature search remains
unverified. The correspondence to arbitrary reduced isomorphic code
representatives uses the source's uniqueness up to coordinate permutation.
[Source Remark 2.6](https://arxiv.org/pdf/2603.10837v1#page=6)

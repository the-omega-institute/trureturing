---
slug: okechukwu-2026-same-span-graceful-lobster-completion
bibkey: okechukwu2026gracefulsupertrees
doi: 10.48550/arXiv.2611.01340
url: https://arxiv.org/abs/2611.01340v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.result
  - D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.minimum_span
---

# Okechukwu’s same-span graceful lobster completion question

## Problem

Obinna Okechukwu, *Graceful supertrees with at most 2m − diam(T) edges*,
section 5, printed page 9, asks

> One may also ask whether the range-relaxed lobster labelings of [4] admit completion to graceful supertrees without enlarging their label interval.

For every nontrivial finite lobster and every labeling produced by the
left-layered construction of Barrientos and Krop, the question is whether
there is a finite graceful tree with an injective adjacency-preserving
embedding of the lobster, preserving all its labels and keeping all host
labels inside the original interval.
[Question](https://arxiv.org/pdf/2611.01340v1#page=9) · [Labeling construction](https://arxiv.org/pdf/1402.0196v3#page=5)

## Motivation

A range-relaxed labeling of a lobster uses distinct labels and edge
differences. Completing those fixed labels would strengthen the lobster
bound into a graceful supertree bound with prescribed labels.

## Gap

The fixed-label completion question is explicit in the source. The
bounded literature screen covered the two versioned papers, arXiv searches
for graceful supertrees and range-relaxed lobster completion, and Rofa’s
work on strongly graceful labelings. It found no settlement in that scope.
[Public preregistration #46305](https://github.com/the-omega-institute/trureturing/issues/46305) · [Rofa](https://arxiv.org/abs/2107.14007)

## Route

Subdivide each edge of the three-edge star once. Root at a diameter
endpoint. The ordered levels have sizes `(1, 1, 1, 2, 2)` and excesses
`(0, 0, 0, 0, 1)`. The tied branches can occur in either order. The formulas
give `B = 5` and labels `(4)`, `(5)`, `(3)`, `(6, 7)`, and `(1, 0)`.

The tree has six edges and diameter four. The labels occupy `[0, 7]`,
attaining the lobster bound. Its edge differences are `1, 2, 3, 4, 5, 7`.
Any graceful completion has at least six edges, so it needs an edge of
difference six. Inside `[0, 7]`, either such edge joins an existing pair
`{0, 6}` or `{1, 7}`. Both pairs already have a length-three path in
the embedded lobster. Adding the edge would form a cycle.

## Falsifier

A discrepancy with the Barrientos–Krop construction or a graceful supertree
preserving the computed labels inside `[0, 7]` defeats the counterexample.
A failure of the proposed extension to be a graceful tree defeats the
attainment argument at span eight.

## Evidence

The finite witness checks verify the star subdivision, root, diameter,
lobster condition, order, excess, label computation and distinct original
edge differences. The refutation quantifies over arbitrary hosts with
bijective vertex labels in the interval determined by their edge count.
Such a bijection also gives a finite representative by relabeling the
host vertices with their labels.

## Triage

The fixed-label question has a negative answer. For this same labeling,
adjoining the path with labels `0, 8, 2` adds one new leaf and one internal
vertex, with edge differences eight and six. The tree now has eight edges
and is graceful. The obstruction throughout `[0, 7]` excludes every
smaller span, so the exact minimum span is eight.

Whether broader families of fixed labelings admit completion with a
uniform additive increase, and what happens when the original labels
can be chosen freely, are separate questions.

## ASSUMED-UNVERIFIED

Publication priority and literature status beyond the bounded screen
remain unverified.

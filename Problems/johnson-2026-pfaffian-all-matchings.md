---
slug: johnson-2026-pfaffian-all-matchings
bibkey: johnson2026convexpfaffian
doi: 10.48550/arXiv.2610.24371
url: https://arxiv.org/abs/2610.24371v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/PerfectMatchings/JohnsonMatchingBound.johnson_conjecture_7_1
---

# Johnson's Pfaffian bound for every perfect matching

## Problem

William Johnson's Conjecture 7.1 asks whether, for a positive, nonincreasing
and log-convex kernel `f` on the positive half-line and a strictly increasing
real tuple `x` of even length, the Pfaffian of the skew kernel matrix is at
least the product of `f(xⱼ − xᵢ)` over the increasing pairs of every
perfect matching. The matrix is zero on the diagonal, has the displayed
kernel value above the diagonal, and has its negative transpose below it.
The empty board has Pfaffian and matching product both equal to one.
[Conjecture 7.1, version 1](https://arxiv.org/pdf/2610.24371v1#page=14) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/40358)

## Motivation

The largest matching product is an unsigned optimization problem. The
Pfaffian adds terms with crossing signs. A comparison with every matching
therefore requires control over cancellation.

## Gap

The published rainbow comparison controls one matching. The conjecture
quantifies over every fixed-point-free involution on the ordered board.

## Route

For any increasing quadruple, the crossing product is bounded above by
both the adjacent product and the nested product. Antitonicity gives the
adjacent comparison. Convexity of `log ∘ f` gives the nested comparison by
interpolating the two middle arguments between the shortest and longest
arguments with complementary coefficients.

Rotate the full board at the upper endpoint of an adjacent matched pair.
The pair becomes the first and last vertices. Symmetry preserves edge
weights under reorientation, and the crossing bijection preserves each
matching's crossing count. Scale
each interior vertex by the reciprocal of its first-edge weight.
The last-edge ratios are nonnegative and nondecreasing. The normalized
interior has nonnegative padded mixed differences. Apply interval
polynomial coefficient positivity to a two-variable substitution. One
variable marks the interval through the first endpoint. The other
marks suffixes through the last endpoint, weighted by successive
last-edge ratio differences. The coefficient with degree one in each
variable is the zero-corner bordered Pfaffian. The corner contributes
its entry times the interior Pfaffian with a positive sign. Cancel
the positive scale product. The interior inherits a cyclic shift of the
increasing order on the surviving vertices. Apply cyclic Pfaffian
invariance on that board to restore the increasing survivor order.

Replacing two crossed pairs with the adjacent pairs weakly increases the
matching weight and strictly decreases the sum of rank spans. A nonempty
noncrossing matching contains an adjacent pair, by choosing a pair of
minimum span. The deletion bound and induction over the half-order then
give the result for every original matching.

## Falsifier

A counterexample would require a specific increasing tuple, a kernel
satisfying all three hypotheses on the entire positive half-line and a
perfect matching whose product exceeds the Pfaffian in the stated sign
convention.

## Evidence

The D5 statement uses `Fin (2*k)` and the existing `P k` matching type.
The bridge sends index `i` to the one-based label `i.val + 1` on the
interval from 1 through `2*k`. It preserves the product and crossing sign.
The coefficient supplier adapts William Johnson's Apache-2.0 Lean
formalization of Theorem 3.2 at `e09d0d825c7609530eeb36f32965f35e2c7d8687`.
The three kernel hypotheses use `Set.Ioi 0`, and the empty order is included.
[Library note](../Library/Convexity/johnson2026convexpfaffian.md)

## Triage

The proof factors through the two four-point comparisons for positive
symmetric weights. Equality holds on the empty board and on the
two-vertex board.

## ASSUMED-UNVERIFIED

The preregistration reports a bounded search for prior settlement. It does
not establish priority.

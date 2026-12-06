---
slug: aceska-lort-ripperger-wilcher-weighted-three-site-minimum-order
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder.eleven_le_ornament_order
---

# Minimum order for three occupied sites under the unshifted weighted join

## Problem

Question 1.11 of Aceska, Lort, Ripperger and Wilcher asks

> Given positive integers $s$ and $k$, what is the fewest number of arcs an
> $s$-node ornament with $k$ vertices can have?

Take $s=3$ under the weighted attachment of Definitions 1.4 and 1.5 at
shift zero. The finite oriented base has a DDM labeling by $1,\ldots,n$.
The finite oriented ornament has a bijective labeling by $n+1,\ldots,n+k$.
Exactly three base vertices are incident to cross arcs in the oriented
DDM join. The feasibility question asks whether the set of internal arc
counts is nonempty at each order $k\le10$.
[Question 1.11](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem11) ·
[Issue #40630](https://github.com/the-omega-institute/trureturing/issues/40630#issuecomment-7450913656)

## Motivation

The order bound identifies which small orders can support the three
site balances before any internal arc count is minimized.

## Gap

The preprint poses the internal arc minimum for arbitrary ornaments.
The case of ten vertices requires infeasibility across all allowed
orders of the base and all internal arc counts of the ornament.

## Route

Each occupied site has two disjoint nonempty sign classes of equal label
sum. Two distinct labels cannot balance one against one, so three sites
require at least nine nonzero internal weights. If exactly nine weights
are nonzero, each site uses an additive triple. Equality between the sums
of six summands and three singletons is impossible when $n\ge3$ and the
largest allowed label is at most $n+10$. If all ten weights are nonzero,
the site balances force an even sum of ornament labels, but the sum
is $10n+55$.

## Falsifier

A three-site unshifted weighted ornament of order at most ten would
contradict the lower bound.

## Evidence

`eleven_le_ornament_order` supplies the lower bound over arbitrary finite
labeled bases and ornaments. `DDMOGWeightedThreeSites.minimum_ten`
supplies an eleven-vertex example and the attained internal arc minimum
at that order.
[Lower bound](../Blueprint/D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/MinimumOrder.md) ·
[Order-eleven construction](https://github.com/the-omega-institute/trureturing/pull/40607)

## Triage

### What the settlement shows

The least feasible order is eleven for the unshifted weighted attachment.
The three-site arc count minimization has an empty feasible set for
orders one through ten and minimum ten at order eleven. The argument
uses the balance and magnitude restrictions of the original attachment.

## ASSUMED-UNVERIFIED

Literature coverage beyond the cited preprint and the related results
recorded in the issue remains unverified.

---
slug: castano-bernard-luca-partition-ratio-conjecture
bibkey: castanobernardluca2021partitionratios
doi: 10.1142/S1793042121500408
url: https://arxiv.org/abs/2011.14601v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.result
---

# Castaño–Bernard–Luca Conjecture 1 on partition ratios

## Problem

Castaño-Bernard and Luca, arXiv:2011.14601v1, §4, p. 9, Conjecture 1:

> If $A \subset \mathbb{Z}_{>0}$ is such that $P_{k+1}, P_{k+2}, \ldots$, then $\rho^{(k)}(n)$ is eventually strictly decreasing.

For each integer k, the
coefficient p⁽ᵏ⁾(n) is the degree-n coefficient of the Euler product
∏ₐ∈A (1 − Xᵃ)⁻¹ multiplied by (1 − X)ᵏ. The ratio ρ⁽ᵏ⁾(n) divides
p⁽ᵏ⁺¹⁾(n) by p⁽ᵏ⁾(n). In the specialization k = 0, every j ≥ 1 is
required. Property Pⱼ requires |A| > j and gcd(A ∖ S) = 1 for every subset
S ⊆ A of cardinality j. [Versioned paper](https://arxiv.org/pdf/2011.14601v1)

## Motivation

The conjecture extends eventual log-concavity of the ordinary partition
numbers to arbitrary allowed-part sets under the paper's deletion conditions.
At k = 0, a strict increase in ρ⁽⁰⁾ at adjacent indices is equivalent to
strict log-convexity of the corresponding coefficient triple when both
denominators are positive.

## Gap

This is a first-tier external named conjecture. The scoped literature check in
#40632 found specialized results for ordinary partitions and fixed finite
prefixes. The searched literature and repository contained no settlement
covering the infinite class in Conjecture 1.
[Preregistration and search scope](https://github.com/the-omega-institute/trureturing/issues/40632)

## Route

Begin with {1, 2, 3}. For a finite prefix, retain all its parts and add an
interval [L, n + 1] above the previous certified triple, choosing
L + 1 ≤ n and n + 1 < 2L. Every partition of a degree m at the new triple
uses zero or one part in this interval. For L ≤ m ≤ n + 1, the coefficient
is the old coefficient at m plus the sum of the old coefficients of degrees
0 through m − L. The count for the parts 2 and 3 gives the starting estimates
for the induction on the finite prefix. The scale inequalities make the
center coefficient times the new second difference exceed the product of the
two first differences. The new coefficient triple is strictly log-convex.

Take the union of these nested prefixes. Each new interval starts above the
previous certified degrees, so the union preserves every certified triple.
It contains consecutive pairs above every bound. A pair above the maximum
part removed survives any finite deletion, and its two members have gcd one.
The union is infinite and the allowed part 1 makes every coefficient positive.

## Falsifier

For every cutoff N, the same set A supplies n ≥ max(N, 1) with
p⁽⁰⁾(n)² < p⁽⁰⁾(n − 1) p⁽⁰⁾(n + 1). Dividing with positive denominators
gives ρ⁽⁰⁾(n) < ρ⁽⁰⁾(n + 1). This violates eventual strict decrease while
every required Pⱼ holds.

## Evidence

`D5/S3/Combinatorics/Partitions/CastanoBernardLucaPartitionRatioRefutation.result`
has type `¬ claim`. The Lean coefficient is the cardinality
of the Mathlib restricted partition carrier. Mathlib's
`Nat.Partition.hasProd_powerSeriesMk_card_restricted` identifies its
series with the paper's Euler product. Multiplication by 1 − X gives the
numerator, using the zero extension at degree −1. The exact coefficient
and ratio identifications were checked in Lean. The axiom closure of the
settling theorem is `Classical.choice`, `Quot.sound`, and `propext`.

## Triage

Refuted. The admission basis is `open-problem-resolution` under #40632.
The designated public refutation theorem is exempt from four-slot registration
under §3.9. Every other theorem in the module is private.

- **Proved:** The separation of the intervals preserves earlier coefficient
  triples and permits arbitrarily late strict increases in one set. After
  every finite deletion the surviving parts still have gcd one. These
  conditions permit the local coefficient variation used by the counterexample.
- **Published scope:** The paper's theorem on Petersson's partition limit
  precedes Conjecture 1. Its proof uses the Tauberian hypotheses established
  there. The assertion following equation (5) is a route through eventual
  monotonicity at k = −1. The counterexample is at k = 0.
- **Open here:** Which additional constraints on the distribution of the
  allowed parts ensure eventual log-concavity, and what happens at other
  difference orders for this witness.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature search is unverified.

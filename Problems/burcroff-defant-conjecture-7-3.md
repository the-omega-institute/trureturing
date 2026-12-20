---
slug: burcroff-defant-conjecture-7-3
bibkey: burcroffdefant2020powers
doi: 10.1016/j.disc.2020.112017
url: https://arxiv.org/abs/1907.09451v2
triage: theorem
motivation_gids:
  - D5/S1/Words/Patterns/DerangementRatioNonconvergence.Contains
---

# Burcroff–Defant Conjecture 7.3

## Problem

> For every positive integer t, the set Ξ(idₜ ⊖ 1) is finite.

For a fixed $t>0$, the pattern is $23\cdots(t+1)1$.
Its order set contains the orders of permutations of arbitrary positive
finite degree that avoid this classical subsequence pattern in every
positive power. [Original, §7, p. 14](https://arxiv.org/pdf/1907.09451v2#page=14)

## Motivation

Classical containment is already formalized by an order embedding
of positions and equivalence of the order comparisons of their values.
Applying this relation to every positive power links avoidance to cycle
lengths and to the possible orders.

## Gap

The paper gives the $t=2$ case by Theorem 1.5 and notes that $t=1$
is trivial. The uniform claim for all positive $t$ is the target.
[Preregistration and bounded literature check](https://github.com/the-omega-institute/trureturing/issues/45266)

## Route

| Published clause | Lean object |
| --- | --- |
| $t>0$ | `(t : ℕ) (ht : 0 < t)` |
| $\mathrm{id}_t\mathbin{\ominus}1$ | `skewPattern t = finRotate (t + 1)`, with zero-based values $1,\ldots,t,0$ |
| Classical containment | `DerangementRatioNonconvergence.Contains` |
| Every positive power | `PowerAvoids t π` |
| Some positive degree and order $a$ | `∃ (n : ℕ), 0 < n ∧ ∃ π : Equiv.Perm (Fin n), PowerAvoids t π ∧ orderOf π = a` |
| Finite set of such orders | `(Xi t).Finite` |

An order isomorphism transports each cycle to its own ordered positions.
A full cycle permits a simultaneous choice of two inverse images in the
upper half. The three pairwise common-chain ranks then bound the number of
points in the lower half. The cycle-length bound gives a common multiple
for the order.

## Falsifier

A family of arbitrarily large orders at any fixed positive $t$ would
disprove the conjecture. A power-avoiding cycle longer than $2(t-1)^3$
at $t\ge2$ would disprove the quantitative bound used in the proof.

## Evidence

The Lean owner gives `Xi 1 = {1}`, the cycle bound $2(t-1)^3$ for $t\ge2$,
and finiteness for every positive $t$. At every natural $t$, the order
divides the least common multiple of the positive lengths through
$2(t-1)^3$. At $t=0$ and $t=1$, powerful avoidance forces the identity
and the empty interval has least common multiple $1$.
The $t=3$ case gives divisibility by $720720$, a bound for
Question 7.2. The exact set Ξ(2341) lies outside this result.

## Triage

Tier 1 numbered conjecture. The formal claim is finiteness in all positive
parameters, with quantitative bounds derived in the same proof.

## ASSUMED-UNVERIFIED

Publication priority outside the bounded literature check remains unverified.
Four-slot registration requires exact source binding, whole-family variation
and sensitivity, and compiled evidence for the public theorems.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/45266) ·
[Reg #45272](https://github.com/the-omega-institute/trureturing/issues/45272)

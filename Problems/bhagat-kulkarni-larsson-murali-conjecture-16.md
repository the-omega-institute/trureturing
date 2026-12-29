---
slug: bhagat-kulkarni-larsson-murali-conjecture-16
bibkey: bhagatkulkarnilarssonmurali2026tiebreaking
doi: null
url: https://arxiv.org/abs/2510.24280v2
triage: theorem
motivation_gids:
  - D5/S0/Certificates/SelfInterestConventionDeviationGain.outcome_recurrence
---

# Zero-sum scores and antagonistic payoffs for three subtraction moves

## Problem

With three positive moves \(a<b<c\), suppose \(b\le 2a\) or \(c\ge a+b\).
Conjecture 16 asks whether the zero-sum value equals the mover's payoff minus
the opponent's payoff under antagonistic play at every nonnegative heap.
The subtraction is in the integers. [Conjecture 16, §5, p. 12](https://arxiv.org/pdf/2510.24280v2#page=12)

| Source clause | Lean counterpart |
| --- | --- |
| Three distinct positive moves | \([a,b,c]\) with \(0<a<b<c\) |
| Either spacing condition, including equality | \((b\le 2a)\lor(c\ge a+b)\) |
| Every nonnegative heap | \(\forall h:\mathbb N\) |
| Score and antagonistic payoffs | \(\mathrm{scoreAt}([a,b,c],h)\) and \(\mathrm{outcome}([a,b,c],\mathrm{AvA},h)\) |

## Motivation

Both recurrences use the same moves, but optimize different quantities. The
spacing conditions ensure a legal move can realize the most favorable
values used by both recurrences.

## Gap

AlyciaBHZ previously gave the full hand proof and the Lean proof of the
two-move identity. The contribution here formalizes the full three-move
argument using the production antagonistic evaluator. [Hand proof](https://github.com/the-omega-institute/trureturing-research/issues/331) · [Two-move proof](https://github.com/lean4human/L4H-20261211-061833-6285-TwoMoveZeroSumScoresEqualAntagonisticPayoffDifferences/pull/3)

## Route

A legal move \(s\) has candidate pair \((s+B(h-s),A(h-s))\). Assuming
agreement below \(h\), the candidate zero-sum score is the difference of
these coordinates. The block induction constructs a candidate with maximal
first coordinate and minimal second coordinate among all available
candidates. It therefore realizes both recurrences at \(h\).

The block width is \(c\). For \(c\ge 2b\), two-move profiles control the
remainders. For \(b\le 2a\) and \(c<2b\), shorter-move comparisons give the
profiles across the largest-move boundary. In the remaining separated range
\(2a<b\) and \(a+b\le c<2b\), the remainder profile uses the first crossing
of the cutoff \(b\) by stride \(c-b\).

## Falsifier

A counterexample would give positive \(a<b<c\), an admissible spacing
condition and a heap whose signed payoff difference differs from its
zero-sum score. Both evaluations must use the original legal-move and
antagonistic tie-breaking rules.

## Evidence

The [recurrence module](../D5/S3/Combinatorics/Games/SubtractionGameRecurrence.lean) checks the two evaluators. The full equality is in the
[conjecture module](../D5/S3/Combinatorics/Games/SubtractionGameConjectureSixteen.lean).
The Lean declaration states the equality against the production
antagonistic payoff evaluator. [Exact topic](https://github.com/lean4human/L4H-20261211-061903-DF16-ZeroSumAndAntagonisticPlayInThreeMoveSubtractionGames) · [Formalization record](https://github.com/the-omega-institute/trureturing/issues/47975)

## Triage

The original inclusive disjunction is covered for all heaps. The argument
does not classify three-move sets outside these two sufficient conditions.

## ASSUMED-UNVERIFIED

The proof makes no claim about worldwide priority or agreement outside the
two spacing conditions.

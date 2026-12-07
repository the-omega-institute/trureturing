---
slug: banakh-ravsky-2019-problem-9
bibkey: banakhravsky2019zerosum
doi: 10.48550/arXiv.1903.03577
url: https://arxiv.org/abs/1903.03577v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.result
---

# Classification of real sets at the half-cardinality threshold

## Problem

For every finite decomposable real set D and integer n ≥ 2 with z(D) = |D|/2 = n, does there exist a real r with D = rDₙ? [Problem 9, §1, p. 2](https://arxiv.org/pdf/1903.03577v3#page=2)

## Motivation

This would extend the classification in Proposition 8 beyond n equal to 2 or 3.

## Gap

The v3 paper gives the half-cardinality bound for sizes two through seven and the equality classification for n equal to 2 or 3. The existence theorem of Lev, Nagy and Pál Pach gives a nonempty zero-sum subset in arbitrary abelian groups. The public Mathematics Stack Exchange and MathOverflow answer threads supply no solution to this endpoint in the material checked. [Primary text](https://arxiv.org/pdf/1903.03577v3#page=2) [Existence theorem](https://arxiv.org/abs/2101.02586v1) [Mathematics Stack Exchange](https://math.stackexchange.com/questions/2418) [MathOverflow](https://mathoverflow.net/questions/16857)

## Route

For k ≥ 1 put h = 2^k. Take the three negatives −4h, −3h, −2h, the powers 1, 2, …, h, and the three positives 4h + 1, 5h + 1, 6h + 1. The negatives decompose using −2h and h. Each power beyond 1 is twice its predecessor, and 1 = (4h + 1) − 4h. The three largest positives decompose using −2h or h and another of those positives.

In a nonempty zero-sum subset, omitting all three largest positives forces the sum to be strictly positive or strictly negative. The powers sum to 2h − 1, which is below the magnitude of every negative. Taking two of the largest positives already exceeds 9h, the sum of all negative magnitudes. Exactly one is therefore chosen. Modulo h the powers below h must sum to h − 1, so all k are chosen. The largest positive chosen exceeds 4h, so at least two negatives are needed. The k lower powers together with 4h + 1, −3h and −2h attain k + 3.

Set k = 1 and embed the integer set in the reals. This gives z(D) = 4 and |D| = 8.

## Falsifier

The set has five positive and three negative elements. D₄ has four of each sign. A positive scale preserves both counts and a negative scale exchanges them. A zero scale gives {0}. Every real scale is thus excluded.

## Evidence

The Lean claim uses finite sets and the paper's convention z(D) = |D| + 1
when no nonempty zero-sum subset exists. Decomposability includes nonemptiness
and permits a decomposition with equal summands. The designated theorem
proves the literal negation of the quantified claim.
[Lean source](../D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.lean)
[Source note](../Library/Algebra/banakhravsky2019zerosum.md)
[Preregistration #40120](https://github.com/the-omega-institute/trureturing/issues/40120)

## Triage

The counterexample settles Problem 9. [Lean refutation](../D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9.lean)

## ASSUMED-UNVERIFIED

Priority beyond the cited sources is unverified.

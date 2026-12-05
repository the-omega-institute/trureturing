---
slug: banakh-ravsky-2019-problem-5
bibkey: banakhravsky2019zerosum
doi: 10.48550/arXiv.1903.03577
url: https://arxiv.org/abs/1903.03577v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.result
---

# The half-cardinality bound for decomposable real sets

## Problem

Does every finite decomposable subset D of the reals satisfy z(D) ≤ |D|/2? [Problem 5, §1, p. 2](https://arxiv.org/pdf/1903.03577v3#page=2)

## Motivation

This bound would extend Proposition 7 from sets of sizes two through seven to all finite sizes.

## Gap

The v3 paper gives the half-cardinality bound for sizes two through seven and the equality classification for n equal to 2 or 3. The existence theorem of Lev, Nagy and Pál Pach gives a nonempty zero-sum subset in arbitrary abelian groups. The public Mathematics Stack Exchange and MathOverflow answer threads supply no solution to this endpoint in the material checked. [Primary text](https://arxiv.org/pdf/1903.03577v3#page=2) [Existence theorem](https://arxiv.org/abs/2101.02586v1) [Mathematics Stack Exchange](https://math.stackexchange.com/questions/2418) [MathOverflow](https://mathoverflow.net/questions/16857)

## Route

For k ≥ 1 put h = 2^k. Take the three negatives −4h, −3h, −2h, the powers 1, 2, …, h, and the three positives 4h + 1, 5h + 1, 6h + 1. The negatives decompose using −2h and h. Each power beyond 1 is twice its predecessor, and 1 = (4h + 1) − 4h. The three largest positives decompose using −2h or h and another of those positives.

In a nonempty zero-sum subset, omitting all three largest positives forces the sum to be strictly positive or strictly negative. The powers sum to 2h − 1, which is below the magnitude of every negative. Taking two of the largest positives already exceeds 9h, the sum of all negative magnitudes. Exactly one is therefore chosen. Modulo h the powers below h must sum to h − 1, so all k are chosen. The largest positive chosen exceeds 4h, so at least two negatives are needed. The k lower powers together with 4h + 1, −3h and −2h attain k + 3.

Set k = 3 and embed the integer set in the reals. Integer casting preserves each decomposition, cardinality and zero-sum subset.

## Falsifier

The ten-element set has least nonempty zero-sum size 6, while half its cardinality is 5.

## Evidence

The Lean claim uses finite sets and the paper's convention z(D) = |D| + 1
when no nonempty zero-sum subset exists. Decomposability includes nonemptiness
and permits a decomposition with equal summands. The designated theorem
proves the literal negation of the quantified claim.
[Lean source](../D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.lean)
[Source note](../Library/Algebra/banakhravsky2019zerosum.md)
[Preregistration #40120](https://github.com/the-omega-institute/trureturing/issues/40120)

## Triage

The counterexample settles Problem 5. [Lean refutation](../D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5.lean)

## ASSUMED-UNVERIFIED

Priority beyond the cited sources is unverified.

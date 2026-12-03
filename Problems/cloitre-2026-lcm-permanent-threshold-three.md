---
slug: cloitre-2026-lcm-permanent-threshold-three
bibkey: cloitre2026primeslcm
doi: 10.48550/arXiv.2510.18891
url: https://arxiv.org/abs/2510.18891v3
triage: theorem
motivation_gids:
  - D5/S3/Arith/Primes/CloitreLCMThresholdRefutation
---

# Cloitre's universal permanent threshold bound

## Problem

Benoît Cloitre asks in §7.4 of *Primes in LCM recurrences*, arXiv:2510.18891v3, “Is t₀(p) ≤ 3 for all primes?” Definition 3.5 counts primes q ≤ m with q ≠ 3 and p dividing q+1. Definition 5.1 takes the least t ≥ 1 for which the stock at p^k−1 is at least k for every k ≥ t. Thus the question is whether every prime has an admissible threshold t ≤ 3. [Versioned PDF](https://arxiv.org/pdf/2510.18891v3#page=23)

## Motivation

The threshold controls how far the 1-hit stock must be checked before it stays sufficient at every prime-power checkpoint.

## Gap

Remark 5.4 already lists t₀(2) = 4 as a numerical candidate from a finite range. The required all-exponent bound at p = 2 follows from Bertrand's postulate. Historical priority remains unverified. [Remark 5.4](https://arxiv.org/pdf/2510.18891v3#page=10)

## Route

At p = 2 and k = 3, the eligible primes are exactly 5 and 7. Stock two refutes all proposed thresholds t ≤ 3. At k = 4 the eligible primes are 5, 7, 11 and 13. For each k ≥ 4, Bertrand's postulate gives a prime strictly between 2^k−1 and 2^(k+1)−1. It exceeds three and is odd, so it contributes an additional hit. All earlier hits remain eligible. Induction gives stock at least k for every k ≥ 4, hence the admissible thresholds are precisely t ≥ 4.

## Falsifier

The counterexample would fail if the stock at p = 2 and k = 3 were at least three. The exact least-threshold claim would fail if the stock were below k at any checkpoint with k ≥ 4.

## Evidence

The Lean module proves the literal negation of the universal claim and the exact admissibility criterion at p = 2. The finite stocks use kernel decision procedures. The induction uses `Nat.exists_prime_lt_and_le_two_mul` from Mathlib. [Preregistration #38435](https://github.com/the-omega-institute/trureturing/issues/38435)

## Triage

Theorem. Exponent three refutes the universal bound, and the prime interval argument settles the exact threshold at modulus two.

## ASSUMED-UNVERIFIED

The bounded literature search covered the arXiv version history, related OEIS entries A135504 and A135506, and the repository catalogue. Later citing literature and historical priority remain unverified.

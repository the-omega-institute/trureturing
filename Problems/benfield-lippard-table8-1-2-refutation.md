---
slug: benfield-lippard-table8-1-2-refutation
bibkey: benfieldlippard2025pisanozeros
doi: null
url: https://arxiv.org/abs/2407.20048v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.result
---

# Benfield–Lippard Table 8, the unrestricted `(1, 2)` reading

## Problem

Brennan Benfield and Oliver Lippard, *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*, arXiv:2407.20048v2, Section 5, Conjecture 5.2 and Table 8. On the literal reading without additional parity hypotheses, the table predicts that when the two input orders are `1` and `2`, the order at the least common multiple is `2` for the `(a,-1)` recurrence.

For `a = 4`, the recurrence is

`F₀ = 0`, `F₁ = 1`, `Fₙ₊₂ = 4Fₙ₊₁ − Fₙ`.

The formal claim uses the unrestricted reading for `|a| > 2` and moduli greater than one.
Theorem 4.27 requires both moduli to be odd when the coefficient is even.
The example falls outside that restriction. [Conjecture 5.2 and Table 8](https://arxiv.org/pdf/2407.20048v2#page=14)

## Motivation

Local zero counts discard the positions of the zeros within each period. The zero count at
the least common multiple depends on which zero positions coincide over a common period.

## Gap

Theorem 4.27 requires both moduli to be odd when the coefficient is even, leaving the
unrestricted `(1, 2)` reading of Table 8 outside its scope. The preregistration records
the bounded comparison. [Issue #44667](https://github.com/the-omega-institute/trureturing/issues/44667)

## Route

Iterate the pair of residues by `(x,y) ↦ (y,4y−x)` starting at `(0,1)`.
The first return gives the least positive period. Count the zero residues on the half-open
period block starting at zero.

| Modulus | Least period | Residues in the period | Zero count |
| --- | --- | --- | --- |
| 2 | 2 | 0, 1 | 1 |
| 3 | 6 | 0, 1, 1, 0, 2, 2 | 2 |
| 6 | 6 | 0, 1, 4, 3, 2, 5 | 1 |

## Falsifier

For `a = 4`, `m = 2`, and `n = 3`, check the first positive returns of `(0,1)` modulo
`2`, `3`, and `6` and count zeros over the corresponding least periods. An earlier
positive return or a zero count different from the listed value would invalidate this witness.

## Evidence

`D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.result` negates the unrestricted
Table 8 cell. It proves leastness by checking every earlier positive shift and computes
each zero count using the same recurrence as the period proof.

## Triage

The modulus-three zeros occur at indices zero and three. The modulus-two zeros occur
at even indices, leaving only zero as a common zero in the period of length six.
The parity-restricted reading remains unresolved here.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44667)

## ASSUMED-UNVERIFIED

The literature comparison is bounded to the cited preprint and repository search. No publication-priority claim is made.

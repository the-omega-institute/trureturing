---
slug: nathanson-additive-h-bases-problem-12-1
bibkey: nathanson2026hbases
doi: null
url: https://arxiv.org/abs/2605.26425v3
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.result
---

# Refutation of Nathanson's additive h-basis weak inequality

## Problem

Problem 12(1) asks whether for all integers `h >= 2` and `k >= 2` and every
`k`-element integer set `A` with a negative element and `0 in hA`, the largest
covered initial segment endpoint `ell_h(A)` is at most the maximum
`n-flat_h(k)` among nonnegative `k`-element sets. The sumset `hA` uses exactly
`h` summands and allows repetitions.

## Motivation

Part (2) has an equality counterexample at `h = 2` and `k = 3`. Part (1) asks
whether a negative generator can yield a strict gain. [Part (2) issue](https://github.com/the-omega-institute/trureturing/issues/8540)

## Gap

Ronald Alter and Jeffrey A. Barnett reproduce Henrici's eleven-element signed
basis on printed page 209. Its pair sums cover every integer from 0 to 48,
and 49 is absent. In particular, 0 is the sum of -1 and 1. Table 1 gives
the nonnegative endpoint 46 for ten positive denominations and at most two
stamps. Adjoining 0 converts that convention to eleven nonnegative generators
and exactly two summands. Conversely a nonnegative basis covering 0 must
contain 0. These data already imply the universal weak inequality is false.
[Alter and Barnett, Table 1 and the following paragraph](https://notatt.com/postage-stamps.pdf#page=4)

This certificate treats the separate four-generator instance supplied by the
requester in [the preregistration](https://github.com/the-omega-institute/trureturing/issues/37961).
Table 1 also gives the positive value 89 at eight stamps and three denominations.
Challis lists the attaining denominations 1, 9 and 14, and describes the
two-denomination range used in the cutoff. [Challis, Table 700](https://arxiv.org/pdf/1311.1024#page=189) ·
[Two-denomination range](https://arxiv.org/pdf/1311.1024#page=115)

Van Doorn, Monticone, and Nathanson compare the two maxima for
three-element sets, indexed there by `k = 2`. Their weak inequality holds
at that cardinality for every positive `h`. [Citing paper, §1 and Theorems 4.1–5.1](https://arxiv.org/pdf/2610.19470v2#page=2)

## Route

The eightfold sumset of `{-4, 1, 13, 14}` covers `[0,99]` and omits 100.
For a nonnegative four-set, covering `[0,90]` forces the form
`{0,1,b,c}` with `2 <= b < c`. The integer 9 is missing when `b >= 10`.
For `2 <= b <= 9`, the integer `g(b) = 9 + (b-1)(10-b)` is missing if
`c > g(b)`. Sums without `c` are below `g(b)` with at most `10-b` copies
of `b` and above it with more copies. Kernel reduction checks all 148
pairs under these bounds. The nonnegative set `{0,1,9,14}` attains 89, so
the negative set improves the endpoint by 10 at these parameters.

## Falsifier

The signed endpoint is certified by checking coverage through 99 and the absence
of 100. The nonnegative endpoint is certified by a set that covers through 89
and the exclusion of every four-set from covering through 90.

## Evidence

- Preregistration [#37961](https://github.com/the-omega-institute/trureturing/issues/37961)
- [Nathanson, arXiv:2605.26425v3, printed page 9](https://arxiv.org/pdf/2605.26425v3#page=9)
- Lean declaration `D5/S3/Arith/Additive/NathansonAdditiveHBasisWeakRefutation.result`

## Triage

The universal weak inequality in Problem 12(1) is refuted by the endpoints
99 and 89 at `h = 8` and `k = 4`.

## ASSUMED-UNVERIFIED

The original registration records an earlier four-element candidate report.
The primary evidence above establishes a prior published counterexample
at a different cardinality. Priority of the particular four-element signed
witness and the unpublished earlier report remain unverified.

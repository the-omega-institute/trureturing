---
slug: oeis-a400093-successive-ratio
bibkey: shentu2026a400093
doi: null
url: https://oeis.org/A400093
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SubsetSums/ShentuCounts.ratioResult
---

# A bound on successive subset counts

## Problem

[Buyun Shentu, OEIS A400093, revision 11, line 11](https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A400/A400093.seq)
gives a conditional argument using the hypothesis
“a(k+1) <= (3/2)^(1/8)*a(k) for all k >= 78” and records it as unproved.
The first three terms are 1, 2 and 3. Each later term counts the subsets
of earlier positions whose weights sum to the index.

### Statement echo

| Source clause | Lean declaration | Interpretation |
| --- | --- | --- |
| Indexed subsets in lines 5 and 6 | `shentu`, `count_step` | Equal weights remain independently selectable. |
| All k from 78 | `bound` | The comparison includes k = 78. |
| Eighth root of 3/2 | `ratioResult` | For nonnegative weights the exact inequality is 2 a(k+1)^8 ≤ 3 a(k)^8. |

## Motivation

[Issue 46571](https://github.com/the-omega-institute/trureturing/issues/46571)
asks whether adding a position can cause a large increase between neighboring
coefficients. We study an integer difference whose sign controls the ratio.

## Gap

In a product of factors 1+x^w, appending a factor shifts every earlier
difference by w. Some small degrees have negative differences. A proof
of nonnegativity for all later degrees must account for those translated
deficits at every step.

## Route

After j positions write S for their total and p(t) for the number of
subsets of sum t. Set p(−1) = 0 and define

    Δ(t) = 2455 p(t−1) − 2342 p(t).

The difference row extends through degree S+1. Adding a position of
weight w replaces it by the sum of itself and its translate by w.
For j ≥ 30 we maintain three estimates on the differences.

* Δ(t) ≥ −28583 everywhere.
* Δ(t) ≥ 0 from degree 79 onward.
* For t ≥ 79, Δ(t) ≥ 28583 (min(t,S+1−t) − j − 88).

In the coefficient row, for j+1 ≤ t ≤ S−j−1 we also maintain
p(t) ≥ min(t,S−t)+88. As in the [lower-bound proof](oeis-a400093-shentu-subset-counts.md),
the two copies overlap. At the next index the coefficient bound gives
w ≥ j+89. Substitution into the cumulative gap estimate at t = j+1
gives 3w+9j ≤ S.

When 0 ≤ t−w < 79 the old row has distance t from its nearer end,
and t ≥ j+89. The last estimate supplies at least 28583 to absorb the
translated deficit. Increasing j by one pays for this loss. When both
differences are nonnegative, either one already supplies the needed
distance or the two copies meet across their centers. In that crossing
region the two distances add to S+1−w, while the new distance is at
most (S+1+w)/2. Their excess is at least (S+1−3w)/2, enough to pay the
extra allowance.

The kernel checks the row after thirty positions, with S = 1117
and cumulative count 1135 below degree 31. This starts the induction.
For k ≥ 78 we have p(k+1) = a(k+1) in row k and p(k) = a(k), since
a(k) > k. Hence Δ(k+1) ≥ 0 gives 2342 a(k+1) ≤ 2455 a(k). Taking eighth
powers finishes the argument because 2·2455^8 ≤ 3·2342^8.

## Falsifier

Any k ≥ 78 with 2 a(k+1)^8 > 3 a(k)^8 would disprove the conjecture.
The row argument covers all such k without a finite upper cutoff.

## Evidence

In [ShentuCounts.lean](../D5/S3/Combinatorics/SubsetSums/ShentuCounts.lean),
`audit_sound` checks the entire row including its zero tail.
`verifyRatio_sound` links the row to the original recurrence.
`ratioSeed` instantiates the checker and `Ratio.step` propagates the bounds.
The diagonal comparison in `bound` feeds `sharpBound`, `eighth` and `ratioResult`.
The same initial row gives the coefficients 2342 and 2455 at degrees 82
and 83. All weights after the thirtieth exceed 83 by the bulk estimate.
Thus `atSmall` identifies the two coefficients with a(82) and a(83).
Since the counts in the stated range are positive, their ratio attains
the upper bound at index 82.

## Triage

| Finding | Evidence | Scope |
| --- | --- | --- |
| The successive ratio bound holds. | `ratioResult` | Every k ≥ 78. |
| The exact maximum is 2455/2342. | `sharpBound` | Attained at index 82. |

## ASSUMED-UNVERIFIED

No claim of priority follows from the search in issue 46571.
An upper bound on a ratio leaves strict monotonicity undecided.

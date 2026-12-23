---
slug: oeis-a400093-shentu-subset-counts
bibkey: shentu2026a400093
doi: null
url: https://oeis.org/A400093
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/SubsetSums/ShentuCounts.result
---

# Do Shentu’s subset counts exceed their indices?

## Problem

Buyun Shentu’s [OEIS A400093, revision 11](https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A400/A400093.seq)
asks in line 11 whether “a(n) > n for all n >= 8.” Lines 5 and 6 prescribe
the terms 1, 2, 3 and define each subsequent term by counting subsets of
earlier indices whose values sum to the current index.

### Statement echo

| Source clause | Lean declaration | Interpretation |
| --- | --- | --- |
| First three terms | `shentu` | The seed parameter is three. |
| Earlier positions | `subsetPrefix` | At index n+1, position j in the range of length n represents j+1. |
| Equal values can be selected independently | `count` | Subsets contain indices. The weight function need not be injective. |
| Every n from eight onward | `result` | For each natural n with 8 ≤ n the strict inequality n < shentu n holds. |

## Motivation

The question concerns a recurrence in which each coefficient becomes a new
weight. If that weight is too large, the shifted distribution can leave a gap.
The challenge is to control both the height of a coefficient and the location
of the next shift. See [issue 46559](https://github.com/the-omega-institute/trureturing/issues/46559).

## Gap

Shentu gives a sufficient condition on successive terms in line 11. His
finite checks do not establish that condition for every index. The proof
below works directly with the distribution of all subset sums.

## Route

For a prefix of j ≥ 16 weights, write S for their sum, p(t) for the number of
subsets of sum t, and C(t) for the sum of p(i) over i strictly below t.
After adjoining w, each new row is the sum of the old row and a copy
translated by w. This also holds for C, with zero below the shift.

At j = 16 the total S is 176 and C(17) is 194. The induction maintains
C(j+1) = S+18 and the following bounds.

1. For 8 ≤ t ≤ S−8, p(t) exceeds min(t,S−t).
2. Below 28, the deficit 3p(t)−C(t) is at most nine. For 17 ≤ t < 28,
   p(t) is at least 28 and C(t) is at least 3p(t)+18.
3. For t ≥ 28, C(t)+9 min(j,t) is at least 3p(t)+18 min(t,S).

Since S ≥ 4(j+1), the first bound puts w = p(j+1) above j+1.
The remaining bounds and C(j+1) = S+18 give 3w ≤ S and w ≥ 28.
The shift cannot affect the coefficients through j+1. Consequently
C(j+2) for the new row equals S+18+w.

In the overlap where t > S/2 and t−w < S/2, the two lower bounds add
to more than S−w. This covers the new midpoint because 3w ≤ S.
On either side of the overlap one copy already gives the desired bound.
For the cumulative estimate, a translated coefficient of degree below 28
can cost nine. Whenever t reaches w the allowance 9 min(j,t) increases
by nine in the next row. For t > S the translated cumulative surplus is
at least 9(S−w), enough to pay for an increase of at most 18w.

## Falsifier

An index n ≥ 8 with at most n qualifying subsets would falsify the claim.
The finite seed check addresses indices 8 through 16. The row induction
covers every greater index.

## Evidence

[ShentuCounts.lean](../D5/S3/Combinatorics/SubsetSums/ShentuCounts.lean)
proves the subset split in `count_step`. The kernel checks the initial
weights against their preceding rows in `initial`. The proof of `certify`
covers the zero tail beyond the computed row. The cumulative estimate
`gap_step` and overlap estimate `middle_step` feed `Good.step`, which
propagates the full invariant used by `largeRows` and `result`.

## Triage

| Finding | Evidence | Scope |
| --- | --- | --- |
| The lower bound is unconditional. | Proved in `result`. | Every n ≥ 8, including both endpoints of the finite check. |
| The next weight is at most one third of S. | Proved in `Good.next`. | Every row satisfying the stated invariant. |
| Strict growth is unnecessary for this argument. | Proved by the hypotheses of `Good.step`. | No comparison of adjacent weights occurs in the induction. |
| Strict growth from 15 and the successive ratio bound | Outside this proof. | See the [separate growth argument](oeis-a400093-superpolynomial.md) for the limit question. |

## ASSUMED-UNVERIFIED

Literature completeness remains unverified. The search recorded in issue
46559 covered the OEIS revision, repository sources, GitHub issues and
Crossref. The arXiv and OpenAlex queries were rate limited.

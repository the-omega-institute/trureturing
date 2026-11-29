---
bibkey: mazur2026reciprocal
authors: Michael Mazur
year: 2026
title: A ratio-constrained three-term reciprocal-product inequality
doi: null
url: https://github.com/pro20541/dimitrov-conjectures-lean/blob/95809b59deefd8dfad81e398250aedd7e1aea3b3/FrontierMathLean/ThreeTermInequality.lean
claim: For positive real A, B and C with 1 ≤ r ≤ B/A and r ≤ C/A, their reciprocal product is at least 5 + 2(r + 1/r).
strata_touched:
  - D5/S3/Arith/Divisors/DimitrovLowerBoundsC4C5
license: Apache-2.0
triage: anchor
---

# A three-term reciprocal-product inequality

## Verified locator

https://github.com/pro20541/dimitrov-conjectures-lean/blob/95809b59deefd8dfad81e398250aedd7e1aea3b3/FrontierMathLean/ThreeTermInequality.lean,
declaration `FrontierMathLean.three_term_ratio_inequality`.

The source is attributed to Michael Mazur, with substantive OpenAI Codex
generation under his direction. The repository's pinned source-port
documentation records the original telescope, declaration mapping, immutable
source hashes and [Apache-2.0 license](../../docs/reports/licenses/dimitrov-LICENSE.txt).
See the [C4/C5 Lean analytic supplier](dimitrov2026c4c5.md#lean-analytic-supplier).

The public interface `DimitrovLowerBoundsC4C5.ordered_reciprocal_bound`
specializes that supplier at A=X, B=Y, C=Z and r=R.
Its additional ordering hypotheses imply positivity of Y and Z and the
required bound R≤Z/X. The original local helper retains the adapted
three-term proof and the normalized inequality and monotonicity suppliers.

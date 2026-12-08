---
bibkey: blecher2025casting
authors: Aubrey Blecher, Arnold Knopfmacher, and Michael Mays
year: 2025
title: Casting light on integer compositions
doi: 10.1007/s00010-024-01094-w
url: https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18
claim: "Conjecture 32 asks whether the proportion of square cells lit by northwest light across the ordered compositions of n tends to 3/8."
strata_touched:
  - D5/S3/Combinatorics/Compositions/BlecherIllumination
  - D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts
  - D5/S3/Combinatorics/Compositions/BlecherIlluminationBounds
  - D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit
  - D5/S3/Combinatorics/Compositions/BlecherRealRayCorner
  - D5/S3/Combinatorics/Compositions/BlecherRealRay
license: CC-BY-4.0
triage: anchor
---

# Casting light on integer compositions

## Verified locator

*Aequationes Mathematicae* 99 (2025), pp. 155–173. Conjecture 32 on p. 172 reads:

> The proportion of cells that are lit by North West light in compositions of n tends to 3/8 as n → ∞.

[DOI](https://doi.org/10.1007/s00010-024-01094-w) · [Conjecture 32](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18)

Section 1, pp. 155–157, represents ordered positive parts by column heights and adds the one-based column index minus one to each height in the skew model. Section 3, pp. 161–162, calls a square shaded when at most one point on its boundary is lit and gives the correction for nonfirst record increases of at least two. The first column is fully lit. For a second column of height b after height a, the lit count is zero for b < a, one for b = a, and b − a for b > a. At b = a − 1 the top square can have just its upper-right corner lit by grazing. At positive weight n, all compositions contain n squares and there are 2ⁿ⁻¹ compositions, so the aggregate ratio has denominator n·2ⁿ⁻¹. [Figures 1–2, p. 156](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=2) · [Square-cell rule, p. 161](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=7)

## Generating functions

Theorem 7 gives the lit-square generating function G₂(q) in equation (11), with q tracking the original composition weight. The coefficients at weights 1 through 12 are 1, 4, 10, 25, 57, 130, 287, 629, 1363, 2933, 6271 and 13346. Corollaries 23 and 24, p. 170, give the lit-node and lit-column series G(q) and C(q). Equation (37) states C(q) = (1 − q)G(q). Coefficient comparison gives the first difference of the node totals as the lit-column total. Remark 27, p. 171, rewrites the lit-square series, and Proposition 28 gives the separate nodal limit of 1/2. [Theorem 7, p. 163](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=9) · [Remark 27 and Proposition 28, p. 171](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=17)

Title, author and illumination-statistic searches traced the nodal skew construction to Prodinger's *Visibility problems related to skip lists* and the finite-alphabet square-cell model to Archibald et al.'s *Shedding light on words*. The bounded search found no published settlement of Conjecture 32 in the sources examined. Historical priority beyond those sources remains unverified. [Article and references](https://doi.org/10.1007/s00010-024-01094-w) · [Problem record](https://github.com/the-omega-institute/trureturing/issues/41679)

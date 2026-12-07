---
bibkey: zanello2014koh
authors: Fabrizio Zanello
year: 2014
title: "Zeilberger's KOH theorem and the strict unimodality of q-binomial coefficients"
doi: 10.48550/arXiv.1311.4480
url: https://arxiv.org/abs/1311.4480v2
claim: "The introduction gives the classical finite-product Gaussian q-binomial formula, and Theorem 3 gives fixed-height strict unimodality for q-binomial coefficients with top rectangle parameter at least the bottom rectangle parameter, which is at least five, with its stated exceptions."
strata_touched:
  - D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Combinatorics/zanello2014koh -->
# Zeilberger's KOH identity and fixed-height Gaussian unimodality in Zanello

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.1311.4480
- URL: https://arxiv.org/abs/1311.4480v2
- Locator: the introduction's displayed finite-product formula for the Gaussian
  q-binomial coefficient and its discussion of symmetry and classical
  unimodality.
- Locator: Lemma 1, which states Zeilberger's KOH identity.
- Locator: Theorem 3, which states strict unimodality for rectangle parameters
  `a >= b >= 5`, with the printed finite exception list.

## Applicability

The repository's `gauss_width_product` is the denominator-cleared finite
product identity for the same Gaussian polynomial, with natural-number width
and height parameters. The repository's `gauss_five_first_differences`
specializes the fixed height to `b = 5` and asks only for weak first
differences through the center, `2*t <= 5*a`. The source's strict statement
has the listed exceptions, so this note does not import a strict or
exception-free claim. The Lean declaration supplies the weak inequality for
all natural widths, including its finite boundary cases.

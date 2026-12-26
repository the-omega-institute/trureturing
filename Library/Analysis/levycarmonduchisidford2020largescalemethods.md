---
bibkey: levycarmonduchisidford2020largescalemethods
authors: Daniel Levy, Yair Carmon, John C. Duchi, and Aaron Sidford
year: 2020
title: Large-Scale Methods for Distributionally Robust Optimization
doi: null
url: https://proceedings.neurips.cc/paper_files/paper/2020/file/64986d86a17424eeac96b08a6d519059-Supplemental.pdf
claim: The expected empirical conditional value at risk of bounded losses is a quantile integral against a mixture of order-statistic beta densities.
strata_touched:
  - D5/S3/Analytic/Probability/IIDTopSelection
license: citation-only
triage: anchor
---

# Quantile integral for an expected empirical upper tail

Equations (22) and (32) of the supplement express the empirical upper tail and its expectation. At a tail fraction equal to a positive integer selection budget divided by the sample size, multiplying the empirical tail average by this fraction gives the selected weight per sample coordinate. The same factor applied to its beta mixture gives the binomial rank polynomial.

The Lean result treats nonnegative integrable weights and proves attainment over measurable fractional selections on the original probability space, including the zero budget.

## Verified locator

- [Supplement, equation (22), PDF page 16](https://proceedings.neurips.cc/paper_files/paper/2020/file/64986d86a17424eeac96b08a6d519059-Supplemental.pdf#page=16) and [equation (32), PDF page 21](https://proceedings.neurips.cc/paper_files/paper/2020/file/64986d86a17424eeac96b08a6d519059-Supplemental.pdf#page=21)

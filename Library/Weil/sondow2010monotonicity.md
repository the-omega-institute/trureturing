---
bibkey: sondow2010monotonicity
authors: Jonathan Sondow and Cristian Dumitrescu
year: 2010
title: A monotonicity property of Riemann's xi function and a reformulation of the Riemann hypothesis
doi: 10.1007/s10998-010-1037-3
url: https://arxiv.org/pdf/1005.1104v1
claim: The modulus of the entire xi function is strictly increasing along horizontal half-lines in a zero-free open right half-plane and strictly decreasing in its left-half-plane counterpart.
strata_touched:
  - D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy.shifted_xi_scattering_norm_lt_one
license: citation-only
triage: anchor
---

# Horizontal monotonicity of the modulus of xi

## Verified locator

Theorem 1 and Corollary 1 in https://arxiv.org/pdf/1005.1104v1, p. 2.
https://doi.org/10.1007/s10998-010-1037-3

## Shifted quotient

The critical-line theorem places the zeros of centered xi on the real axis.
The functional equation and conjugation give equal moduli at reflected points.
The horizontal comparison in the original coordinate corresponds to a vertical
comparison for the centered xi function. The Lean proof compares the paired
Hadamard factors and carries a fixed factor's strict bound through the limit.

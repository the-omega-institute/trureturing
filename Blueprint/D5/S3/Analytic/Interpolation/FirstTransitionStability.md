# Stability of the sector-time law from first-transition survival

## Abstract

Uniform error in a first-transition survival curve controls the area between the sector-time tails.

**Definition 1.1 (Strict upper tail).**

Lean statement: `D5/S3/Analytic/Interpolation/FirstTransitionStability.tail`

*Formalization.* `D5/S3/Analytic/Interpolation/FirstTransitionStability.tail` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The tail at t integrates the indicator of w > t against a sector-time law.

**Definition 1.2 (Survival at a uniform phase).**

Lean statement: `D5/S3/Analytic/Interpolation/FirstTransitionStability.survival`

*Formalization.* `D5/S3/Analytic/Interpolation/FirstTransitionStability.survival` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexander J. McNeil and Johanna Nešlehová (2009). *Multivariate Archimedean copulas, d-monotone functions and l1-norm symmetric distributions*. DOI: [10.1214/07-AOS556](https://doi.org/10.1214/07-AOS556). URL: <https://arxiv.org/abs/0908.3750>.

*Commentary.*

The survival at time t is the sector-law average of max(1 − t/w, 0).

**Theorem 1.3 (An error bound for the area between the two tails).**

Lean statement: `D5/S3/Analytic/Interpolation/FirstTransitionStability.tail_area_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/FirstTransitionStability.tail_area_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander J. McNeil and Johanna Nešlehová (2009). *Multivariate Archimedean copulas, d-monotone functions and l1-norm symmetric distributions*. DOI: [10.1214/07-AOS556](https://doi.org/10.1214/07-AOS556). URL: <https://arxiv.org/abs/0908.3750>.

*Commentary.*

For 0 < a ≤ b, take two probability laws on the closed interval [a,b]. If their survival curves differ by at most ε ≥ 0 there, the integral over [a,b] of the absolute difference of their strict upper tails is at most (b−a)ε + b√(2(b−a)ε/a).

Reweight the two laws by the inverse sector time. Integrate the product of two upper-tail indicators to obtain the minimum of their thresholds. The weighted laws have equal first moments, so the minimum-kernel identity bounds the integrated square of their tail difference by 2ε/a. The ordinary tail equals survival plus t times the weighted tail. Cauchy–Schwarz on [a,b] gives the stated area bound.

**Definition 1.4 (Proper-time ordinate).**

Lean statement: `D5/S3/Analytic/Interpolation/FirstTransitionStability.properTime`

*Formalization.* `D5/S3/Analytic/Interpolation/FirstTransitionStability.properTime` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For w > a > 0 and β ≥ 0 the ordinate is β divided by √(w²−a²).

**Definition 1.5 (Weighted difference of sector-time tails).**

Lean statement: `D5/S3/Analytic/Interpolation/FirstTransitionStability.properTimeTailDistanceDensity`

*Formalization.* `D5/S3/Analytic/Interpolation/FirstTransitionStability.properTimeTailDistanceDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At offset x from a, multiply the absolute strict-tail difference by the absolute derivative of the ordinate at a+x.

**Theorem 1.6 (The recovery rate under a negative moment bound).**

Lean statement: `D5/S3/Analytic/Interpolation/FirstTransitionStability.proper_time_tail_distance_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/FirstTransitionStability.proper_time_tail_distance_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander J. McNeil and Johanna Nešlehová (2009). *Multivariate Archimedean copulas, d-monotone functions and l1-norm symmetric distributions*. DOI: [10.1214/07-AOS556](https://doi.org/10.1214/07-AOS556). URL: <https://arxiv.org/abs/0908.3750>.

*Commentary.*

Take 0 < a < b, β ≥ 0, 1/2 < p < 2, and two probability laws on [a,b] with no mass at a. Each law has an integrable negative moment of order p at a, bounded by M ≥ 0. If their survival curves on [a,b] differ by at most 0 < ε ≤ 1, the weighted tail integral is at most C ε^((p−1/2)/(p+1)), where C depends only on a, b, β, p, and M.

The local minimum-kernel identity controls the inverse-weighted tail energy on each interval from its two boundary terms and the signed measure on the interval open at the left. The moment bound controls their mass near a. Away from a, summing the Cauchy–Schwarz bounds over dyadic intervals gives a geometric series. Use ε^(1/(p+1)) as the cutoff, and integrate the negative moment majorant on the interval below it.

## References

- Truth anchor: `D5/S3/Analytic/Interpolation/FirstTransitionStability.properTime`
- Truth anchor: `D5/S3/Analytic/Interpolation/FirstTransitionStability.properTimeTailDistanceDensity`
- Truth anchor: `D5/S3/Analytic/Interpolation/FirstTransitionStability.proper_time_tail_distance_le`
- Truth anchor: `D5/S3/Analytic/Interpolation/FirstTransitionStability.survival`
- Truth anchor: `D5/S3/Analytic/Interpolation/FirstTransitionStability.tail`
- Truth anchor: `D5/S3/Analytic/Interpolation/FirstTransitionStability.tail_area_le`

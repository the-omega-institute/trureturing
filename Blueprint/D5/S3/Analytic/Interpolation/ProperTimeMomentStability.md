# Proper-time recovery under a negative moment bound

## Abstract

A negative sector-time moment controls recovery through the singular proper-time map.

**Definition 1.1 (Proper-time ordinate).**

Lean statement: `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.properTime`

*Formalization.* `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.properTime` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For w > a > 0 and β ≥ 0 the ordinate is β divided by √(w²−a²).

**Definition 1.2 (Weighted difference of sector-time tails).**

Lean statement: `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.properTimeTailDistanceDensity`

*Formalization.* `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.properTimeTailDistanceDensity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At offset x from a, multiply the absolute strict-tail difference by the absolute derivative of the ordinate at a+x.

**Theorem 1.3 (The recovery rate under a negative moment bound).**

Lean statement: `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.proper_time_tail_distance_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.proper_time_tail_distance_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander J. McNeil and Johanna Nešlehová (2009). *Multivariate Archimedean copulas, d-monotone functions and l1-norm symmetric distributions*. DOI: [10.1214/07-AOS556](https://doi.org/10.1214/07-AOS556). URL: <https://arxiv.org/abs/0908.3750>.

*Commentary.*

Take 0 < a < b, β ≥ 0, 1/2 < p < 2, and two probability laws on [a,b] with no mass at a. For each law, (w−a)^(−p) is integrable and its integral is at most M ≥ 0. There is a nonnegative C depending only on a, b, β, p, and M. For every ε ≥ 0 and both laws with survival error at most ε on [a,b], the weighted tail difference is integrable on (0,b−a]. Its integral there is at most C ε^((p−1/2)/(p+1)).

The local minimum-kernel identity controls the inverse-weighted tail energy on each interval from its two boundary terms and the signed measure on the interval open at the left. The moment bound controls their mass near a. Away from a, summing the Cauchy–Schwarz bounds over dyadic intervals gives a geometric series. Use ε^(1/(p+1)) as the cutoff, and integrate the negative moment majorant on the interval below it.

## References

- Truth anchor: `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.properTime`
- Truth anchor: `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.properTimeTailDistanceDensity`
- Truth anchor: `D5/S3/Analytic/Interpolation/ProperTimeMomentStability.proper_time_tail_distance_le`
- Dependency: [D5/S3/Analytic/Interpolation/FirstTransitionStability](FirstTransitionStability.md)

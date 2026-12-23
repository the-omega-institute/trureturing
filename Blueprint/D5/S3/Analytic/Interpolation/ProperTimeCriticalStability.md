# Proper-time stability at the inverse second moment

## Abstract

An inverse second moment yields logarithmic stability for the proper-time law.

**Theorem 1.1 (The critical recovery rate).**

Lean statement: `D5/S3/Analytic/Interpolation/ProperTimeCriticalStability.proper_time_critical_tail_distance_le`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/ProperTimeCriticalStability.proper_time_critical_tail_distance_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take 0 < a < b, β ≥ 0 and M ≥ 0. There is a nonnegative C depending only on a, b, β and M. For each error 0 < ε ≤ 1 and each pair of probability laws on [a,b] with no atom at a, assume their survival error on [a,b] is at most ε and that the inverse second moment of w−a is integrable and at most M for each law. The proper-time weighted tail difference is integrable on (0,b−a], with integral at most C √ε (1 + √log(1/ε)).

Apply the local tail energy identity to the inverse-weighted laws. Keep the right endpoint term and weight the cumulative energy by the negative derivative of the reciprocal squared distance from a. Fubini bounds the resulting cumulative mass terms by the full inverse second moments. Weighted Cauchy–Schwarz gives the square root of the logarithm. The cutoff (b−a)ε^(1/3) also gives a √ε bound on the part next to a.

## References

- Truth anchor: `D5/S3/Analytic/Interpolation/ProperTimeCriticalStability.proper_time_critical_tail_distance_le`
- Dependency: [D5/S3/Analytic/Interpolation/ProperTimeMomentStability](ProperTimeMomentStability.md)

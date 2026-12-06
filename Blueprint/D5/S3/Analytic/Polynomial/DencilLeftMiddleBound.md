# Dencil's left and middle interval comparison

## Abstract

Dencil's strict endpoint comparison through x = 3/4.

**Theorem 1.1 (Strict comparison from degree 117).**

Lean statement: `D5/S3/Analytic/Polynomial/DencilLeftMiddleBound.endpoint_minimum_left_middle_of_odd_degree_ge_117`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Polynomial/DencilLeftMiddleBound.endpoint_minimum_left_middle_of_odd_degree_ge_117` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < t < 1 and odd k ≥ 115, Q(1+t,k+2)(x) is at least Q(1+t,k+2)(−1) on [−1,3/4], with strict inequality for x > −1.

The smooth gain after subtracting its removable endpoint value is at least (1−t)(x+1)/5000. The two short-arc bounds and the middle-arc bound give a positive oscillatory gain everywhere in the interior. The positive beta normalizers preserve the comparison.

## References

- Truth anchor: `D5/S3/Analytic/Polynomial/DencilLeftMiddleBound.endpoint_minimum_left_middle_of_odd_degree_ge_117`
- Dependency: [D5/S3/Analytic/Polynomial/DencilLimitingSecant](DencilLimitingSecant.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilNormalizedCorrelation](DencilNormalizedCorrelation.md)
- Dependency: [D5/S3/Analytic/Polynomial/DencilSmoothCorrelation](DencilSmoothCorrelation.md)

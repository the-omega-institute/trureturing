# Relative weak-gap curvature at the radial threshold

## Abstract

Determine the relative curvature correction along any cap approaching the radial threshold

**Theorem 1.1 (A single curvature asymptotic across the radial threshold).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathWeakGap.all_path_weak_gap_relative_asymptotic`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathWeakGap.all_path_weak_gap_relative_asymptotic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let ρ be the unique root of 40 − 76ρ + 53ρ² − 24ρ³ = 0. As t decreases to zero, suppose c(t) tends to ρ. Use anchor weight one and gap weights t⁵s(t) and t⁵(1−s(t)) where s eventually lies in [0,1]. Let Q be the infimum of the normalized directional Hessian over 0 < u < v ≤ 1 and Euclidean unit directions.

Set W(t) = (1−ρ/c(t))/t, A = (30ρ²−33ρ+36)/(1−ρ), b = (ρ²−2ρ+4)/(4(2−ρ)(1−ρ)), and D = ρ(76−106ρ+72ρ²)/(4(1−ρ)²). With x₊ = max(0,x), let P(w) be the infimum over y > 0 of Ay² + b/y³ + D((y−w)₊²−(−w)₊²). Then (Q−q_c(min(1,ρ/c)))/(t²P(W(t))) tends to one.

The positive scalar coefficient is continuous at each finite offset. It reaches the interior value for w ≥ (3b/(2A))^(1/5). At w = −s⁴, s > 0, it lies between s³L and s³L + (A+D)j²/s², where j = (3b/(2D))^(1/4) and L = (8/3)Dj. The upper bound uses the admissible scaled half-gap j/s.

From any sequence of positive times tending to zero, extract a subsequence whose offsets converge in the extended real line. Preserve the cap on that subsequence and fill the other times with a cap in the same regime. Apply the finite-offset, interior or subcritical theorem. Their scalar normalizations give the same relative limit in every regime.

Convergence to the radial threshold fixes the quadratic and pole coefficients at ρ. For a constant cap ρ < c < 1, the fixed-cap law gives the relative limit (c/ρ)⁵. The share condition keeps both gap weights nonnegative. With c = ρ and s(t) = −2/t⁵ the inner weight is −2, making the directional Hessian in direction (1,0) unbounded below as u tends to zero at fixed v = 1/2.

The pure-anchor baseline is evaluated at the same cap. The offset may change sign or diverge along different subsequences, and the gap share may vary throughout [0,1].

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathWeakGap.all_path_weak_gap_relative_asymptotic`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap](MovingCapWeakGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SaturatedMovingCapWeakGap](SaturatedMovingCapWeakGap.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/SubcriticalJointWeakGap](SubcriticalJointWeakGap.md)

# Trace norm of an unequal Cauchy corner

## Abstract

Full trace norm of a physical Cauchy corner with unequal sides.

**Theorem 1.1 (Uniform logarithmic estimate and thin-side expansion).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyUnequalCorner.unequal_corner_trace_moment_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyUnequalCorner.unequal_corner_trace_moment_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive regularizer a, put r = m/a where m is the finite shorter side. The other side is a finite L ≥ m or the positive half-line. Write θ = arctan(L/a) in the finite case and π/2 on the half-line. The zero-extended kernel 1/(a − i(x + y)) defines a trace-class operator in either orientation. The operator is zero when m is zero.

The trace norm minus log(1 + 2r)/2 lies between zero and √2(1 − exp(−2)/2) + √π√(m/(a + m)). That deviation is strictly positive for positive short width and zero at width zero. For 0 < r < 1, the trace norm divided by √(rθ) differs from one by at most r/(√3(1 − r)). For 0 < r ≤ 1/2, subtracting r times the coefficient defined by the normalized kernel moments B, D and Z leaves absolute error at most 4r². The first moment B equals θ, and the coefficient lies in [−θ/4, −θ/60] for θ > 0. For 0 < r ≤ θ/480 the ratio is below one by at least θr/120.

Positive affine dilation removes the regularizer. Transposing the kernel handles the reverse orientation. The normalized moment formula identifies the coefficient used in the unit-scale thin-side estimate. [Written theorem](https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826).

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyUnequalCorner.unequal_corner_trace_moment_bounds`
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerRectangle](CauchyCornerRectangle.md)
- Dependency: [D5/S3/Analytic/Fourier/CauchyCornerThinSign](CauchyCornerThinSign.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/IntegralKernelTranspose](../../Quantum/Analysis/TraceClass/IntegralKernelTranspose.md)

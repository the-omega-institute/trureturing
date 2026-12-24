# The Cauchy-window norm at short widths

## Abstract

The short-window expansion for the physical Cauchy operator.

**Theorem 1.1 (Quartic expansion with a sixth-order error).**

Lean statement: `D5/S3/Analytic/Fourier/CauchyWindowShort.physical_window_operator_short_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/CauchyWindowShort.physical_window_operator_short_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a real half-width A with 0 < A <= 1/2, let L(A) be the operator norm of the kernel (1-i*(x-y)/2)^(-1) on complex L2 of [-A,A] with probability measure dx/(2*A), and set S(A) = 1 - A^2/12 + 19*A^4/720. Then S(A) - (17/560)*A^6 <= L(A) <= S(A) + (35/1728)*A^6.

Dilation preserves the operator norm. In unit-window coordinates, factoring the kernel denominator gives three rank-one terms and a remainder of operator norm at most A^6/64. The two overlaps with the leading rank-one vector supply the quartic correction to its squared norm. A Rayleigh estimate on the orthogonal complement controls the optimization error.

## References

- Truth anchor: `D5/S3/Analytic/Fourier/CauchyWindowShort.physical_window_operator_short_expansion`
- Dependency: [D5/S3/Analytic/Fourier/CauchyWindowOperator](CauchyWindowOperator.md)

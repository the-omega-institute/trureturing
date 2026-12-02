# Exact decomposition of actual centered Li differences

## Abstract

Actual canonical Li differences split into a zero packet, smooth head and discrepancy tail.

**Theorem 1.1 (Abs kernel le fixed mode).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.abs_kernel_le_fixed_mode`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.abs_kernel_le_fixed_mode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n and real t, the absolute value of K(n,t) is at most (2n+1)/D(t). This fixed-mode decay controls the boundary at infinite height.

**Theorem 1.2 (Error kernel power bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_power_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_power_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, C>=0, t>0 and n natural. If the absolute counting error is at most C t to the one-eighth power, then the absolute value of E(S,t)K(n,t) is at most C(2n+1)t to the minus-fifteen-eighths power.

**Theorem 1.3 (Error kernel tendsto zero).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_tendsto_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and C>=0 satisfying an eventual absolute counting-error bound C t to the one-eighth power, E(S,t)K(n,t) tends to zero for each fixed natural n.

**Theorem 1.4 (Error kernel deriv integrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_deriv_integrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_deriv_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a spectrum S, C>=0 and U>0, assume that the absolute counting error is at most C t to the one-eighth power for every t>U. Then E(S,t) times the derivative of K(n,t) is integrable on (U,infinity) for every natural n.

**Theorem 1.5 (Actual error eventually power bound).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.actual_error_eventually_power_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.actual_error_eventually_power_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given an input hRH to the standard Riemann Hypothesis proposition, there exists C>=0 such that the actual positive zeta spectrum has absolute counting error at most C t to the one-eighth power for all sufficiently large real t. The cumulative logarithmic counting error supplies this bound.

**Theorem 1.6 (Actual centered decomposition).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.actual_centered_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.actual_centered_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every input hRH to the standard Riemann Hypothesis proposition, there exists H>0 such that for every U>=H and natural n, c(n)=p(U,n)-J(U,n)+R(U,n)+r(n), using the actual positive zeta spectrum in the packet and remainder. The packet is inclusive at U and the integral defining R is over t>U. Analytic multiplicities are retained.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.abs_kernel_le_fixed_mode`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.actual_centered_decomposition`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.actual_error_eventually_power_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_deriv_integrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_power_bound`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/ActualDecomposition.error_kernel_tendsto_zero`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Decomposition](Decomposition.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Drift](Drift.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Error](Error.md)
- Dependency: [D5/S3/Weil/ZeroData/CumulativeRvmError](../CumulativeRvmError.md)

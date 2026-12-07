# Partial summation for actual Li zero packets

## Abstract

Inclusive finite zero counts give the exact discrepancy decomposition.

**Definition 1.1 (Centered canonical Li first differences).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.centered`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.centered` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural n, c(n)=lambda(n+1)-lambda(n)-(H(n)-log(2 pi))/2. Lambda denotes the canonical derivative-defined Li coefficient, and H(n) is the nth harmonic number. Both zeroth values are zero.

**Theorem 1.2 (Continuous a).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_a`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_a` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex Cayley amplitude a is continuous on the real line.

**Theorem 1.3 (Continuous q).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_q`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_q` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complex Cayley frequency q is continuous on the real line.

**Definition 1.4 (KernelSlope).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.kernelSlope`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.kernelSlope` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every natural n and real t, the kernel slope is twice the real part of a prime(t) q(t)^n plus a(t)n q(t)^(n-1)qprime(t), with the derivatives expanded in terms of a(t). The natural power n-1 and prefactor n include n=0.

**Theorem 1.5 (Kernel hasDerivAt).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.kernel_hasDerivAt`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.kernel_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, the paired kernel is differentiable at every real t with derivative kernelSlope(n,t).

**Theorem 1.6 (Deriv kernel).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.deriv_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.deriv_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, the derivative function of K(n) equals kernelSlope(n).

**Theorem 1.7 (Continuous kernel).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural n, the paired kernel is continuous on the real line.

**Theorem 1.8 (Continuous kernelSlope).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_kernelSlope`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_kernelSlope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural n, the kernel slope is continuous on the real line.

**Theorem 1.9 (Continuous deriv kernel).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_deriv_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_deriv_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural n, the derivative of the paired kernel is continuous on the real line.

**Theorem 1.10 (Cut tendsto).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.cut_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.cut_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive-ordinate spectrum S, its finite inclusive cutoff sets increase to the complete index set as the real height tends to infinity.

**Definition 1.11 (PositiveZeroEquiv).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.positiveZeroEquiv`

*Formalization.* `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.positiveZeroEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every exhaustive duplicate-free actual ZeroData presentation Z, the indices with positive imaginary part are in bijection with the actual positive nontrivial zeta zeros. The bijection retains the underlying complex zero.

**Theorem 1.12 (Actual pair difference).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_pair_difference`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_pair_difference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the standard Riemann Hypothesis, for every natural n and zero index i the difference of paired Li summands at n+1 and n equals m(i)K(n,Im rho(i)) when the ordinate is positive, and zero otherwise.

**Theorem 1.13 (Actual kernel hasSum).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_kernel_hasSum`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_kernel_hasSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the standard Riemann Hypothesis and every natural n, the sum over the actual positive zeta spectrum of m(j)K(n,gamma(j)) has value lambda(n+1)-lambda(n). These are the canonical derivative-defined Li coefficients.

**Theorem 1.14 (Actual packet tendsto).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_packet_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_packet_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the standard Riemann Hypothesis and every fixed natural n, the actual inclusive finite zero packet tends to lambda(n+1)-lambda(n) as its real height cutoff tends to infinity.

**Theorem 1.15 (Cut filter).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.cut_filter`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.cut_filter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real U<=V, filtering the cutoff at V by gamma(j)<=U gives exactly the cutoff at U.

**Theorem 1.16 (Count eq sum cut).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.count_eq_sum_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.count_eq_sum_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S and real x<=V, the inclusive count N(x) equals the sum over the cutoff at V of m(j) when gamma(j)<=x and zero otherwise.

**Theorem 1.17 (Finite count partial summation).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_count_partial_summation`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_count_partial_summation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let S be a spectrum, U<=V real, and f,fprime real functions with f differentiable everywhere with derivative fprime and fprime continuous. The weighted atom sum up to V minus that up to U equals f(V)N(V)-f(U)N(U)-integral_U^V N(t)fprime(t) dt. Both finite atom sums use inclusive upper endpoints.

**Theorem 1.18 (Finite packet partial summation).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_packet_partial_summation`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_packet_partial_summation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, natural n and real U<=V, p(V,n)-p(U,n)=K(n,V)N(V)-K(n,U)N(U)-integral_U^V N(t) Kprime(n,t) dt.

**Theorem 1.19 (MainTerm hasDerivAt).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.mainTerm_hasDerivAt`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.mainTerm_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each positive real t the smooth count main term has derivative mainDensity(t).

**Theorem 1.20 (MainDensity intervalIntegrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.mainDensity_intervalIntegrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.mainDensity_intervalIntegrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The logarithmic main density is interval integrable between every two real endpoints, including intervals containing zero.

**Theorem 1.21 (Smooth intervalIntegrable).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.smooth_intervalIntegrable`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.smooth_intervalIntegrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural n, the product of the paired kernel and the main density is interval integrable between arbitrary real endpoints.

**Theorem 1.22 (SmoothHead sub).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.smoothHead_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.smoothHead_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural n and arbitrary real U,V, J(V,n)-J(U,n) equals the oriented integral from U to V of K(n,t)mainDensity(t).

**Theorem 1.23 (Finite discrepancy identity).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_discrepancy_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_discrepancy_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every spectrum S, natural n and real 0<U<=V, p(V,n)-p(U,n)-(J(V,n)-J(U,n)) equals E(V)K(n,V)-E(U)K(n,U)-integral_U^V E(t)Kprime(n,t) dt. The error E uses the same inclusive count as the packet.

**Theorem 1.24 (Actual decomposition of limits).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_decomposition_of_limits`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_decomposition_of_limits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the standard Riemann Hypothesis, a natural n and U>0, assume that E(V)K(n,V) tends to zero, that E(t)Kprime(n,t) is integrable above U, and that J(V,n) tends to H(n)-H(floor(n/2))/2-log(4 pi)/2. Then the actual centered coefficient satisfies c(n)=p(U,n)-J(U,n)+R(U,n)+r(n).

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_decomposition_of_limits`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_kernel_hasSum`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_packet_tendsto`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.actual_pair_difference`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.centered`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_a`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_deriv_kernel`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_kernel`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_kernelSlope`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.continuous_q`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.count_eq_sum_cut`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.cut_filter`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.cut_tendsto`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.deriv_kernel`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_count_partial_summation`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_discrepancy_identity`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.finite_packet_partial_summation`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.kernelSlope`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.kernel_hasDerivAt`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.mainDensity_intervalIntegrable`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.mainTerm_hasDerivAt`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.positiveZeroEquiv`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.smoothHead_sub`
- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Decomposition.smooth_intervalIntegrable`
- Dependency: [D5/S3/Weil/Probability/ActualCanonicalLiForwardPairedResolvent](../../Probability/ActualCanonicalLiForwardPairedResolvent.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Angle](Angle.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Core](Core.md)
- Dependency: [D5/S3/Weil/ZeroData/PositiveOrdinateSpectrum](../PositiveOrdinateSpectrum.md)
- Dependency: [D5/S3/Zeros/Endpoints/CanonicalLiLocalExpansion](../../../Zeros/Endpoints/CanonicalLiLocalExpansion.md)

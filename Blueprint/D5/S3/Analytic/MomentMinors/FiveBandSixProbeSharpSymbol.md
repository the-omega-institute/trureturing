# The sharp five-band symbol floor at six probes

## Abstract

The sharp five-band symbol floor is attained under six-probe positivity.

**Theorem 1.1 (An attained lower bound for the full symbol).**

Lean statement: `D5/S3/Analytic/MomentMinors/FiveBandSixProbeSharpSymbol.sharp_six_probe_symbol_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/FiveBandSixProbeSharpSymbol.sharp_six_probe_symbol_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a complex square-integrable generator of positive squared norm, zero almost everywhere outside [b, b+w], with w < L and L > 0. Form the kernel from translates of the normalized autocorrelation spaced by L. The central coefficient is 1, the coefficients beyond the first two sideband pairs are zero, and negative indices carry the conjugate coefficients. Feasible coefficients give positive semidefinite Gram matrices at every real six-probe tuple, including repeated positions.

Put r = 1/(2 cos(π/7)). It lies between 277/500 and 14/25 and solves r³−2r²−r+1 = 0. Put x in (0,1/8), solving (1−x−r²)(1−x²)−((1+r)x+r)² = 0. This x is the largest value in [0,r] for which the consecutive section with sideband coefficients −x and −r is positive semidefinite. For every unit complex phase z, the full symbol 1 + 2 Re(a₁z + a₂z²) is at least 1−2(x+r). The pair a₁ = −x, a₂ = −r is feasible for the same generator and period and attains the bound at z = 1.

Let q = ((1+r)x+r)/(1−x²) and p = xq+r. The positive vector (p,q,1,1,q,p) makes the consecutive quadratic form vanish at the attaining coefficients. Its first-band weight is 2pq+2q+1 and its second-band weight is 2p+2q. The first is at least the second. The doubled section first gives Re(a₂z²) ≥ −r, so the two quadratic forms give the full-phase lower bound.

At the attaining coefficients the all-order gap reduction leaves twelve patterns. The consecutive and doubled sections are certified by the same positive vectors used in the bound. The ten mixed sections have positive integer row weights at x = 1/8 and r = 14/25. Because the weights multiply nonnegative adjacency entries, those row inequalities also hold at the attaining pair. The gap reduction then gives positivity for arbitrary real six-probe tuples.

The bound concerns six-probe positivity. A stationary determinantal point process also requires the full spectral occupation in [0,1] almost everywhere and the local trace-class condition.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/FiveBandSixProbeSharpSymbol.sharp_six_probe_symbol_floor`
- Dependency: [D5/S3/Analytic/MomentMinors/FiveBandGapCompression](FiveBandGapCompression.md)

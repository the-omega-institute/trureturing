# The sharp five-band symbol floor at five probes

## Abstract

Five-probe positivity determines the sharp symbol floor for a normalized five-band kernel.

**Theorem 1.1 (An attained lower bound for the full symbol).**

Lean statement: `D5/S3/Analytic/MomentMinors/FiveBandFiveProbeSharpSymbol.sharp_five_probe_symbol_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/FiveBandFiveProbeSharpSymbol.sharp_five_probe_symbol_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a complex square-integrable generator of positive squared norm, zero almost everywhere outside [b, b+w], with w < L and L > 0. Use the normalized autocorrelation with band period L and complex integer-indexed coefficients a_j. Set a₀ = 1 and a_j = 0 for |j| > 2, with a_{−j} the complex conjugate of a_j. Require the Gram matrix to be positive semidefinite at every real five-probe tuple.

Set r = 1/√3, p = (1+2r)/(2(1+r)), and x = √((p−r)(1−r)/(p+1)). For every complex unit phase z, 1 + 2 Re(a₁z + a₂z²) is at least 1 − 2(x+r). For the same generator and period, a₁ = −x and a₂ = −r give an admissible kernel and attain the bound at z = 1.

At the doubled sites, the positive vector (r,1,2r,1,r) gives a quadratic-form test for the single remaining band. After modulation by the squared phase, it gives Re(a₂z²) ≥ −r. In the consecutive section use (p,q,1,q,p), with q = √(p+1)/2. The first-band coefficient in the form is 2q(p+1), which is at least the second-band coefficient 2p+q². Subtracting the form at the proposed equality pair and using the doubled-site inequality therefore gives the uniform symbol bound.

At the proposed real coefficients, the same two positive vectors saturate the corresponding weighted row inequalities. In a bounded lattice pattern, retain each pair of consecutive unit gaps and set the other gaps to two. Since x ≤ r, the resulting nonnegative matrix subtracted from the identity dominates the original entry by entry. Up to reversing the sites, the three mixed comparison patterns are (1,1,1,2), (1,1,2,2), and (2,1,1,2). Positive integer row weights certify these patterns using x ≤ 1/6 and r ≤ 7/12. The same row inequalities then prove positivity for all 81 gap patterns at the attaining coefficients.

The hypotheses concern order-five positivity. A stationary determinantal point process also requires the full spectral occupation to lie in [0,1] almost everywhere and the local trace-class condition.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/FiveBandFiveProbeSharpSymbol.sharp_five_probe_symbol_floor`
- Dependency: [D5/S3/Analytic/MomentMinors/FiveBandFourProbeSharpSymbol](FiveBandFourProbeSharpSymbol.md)

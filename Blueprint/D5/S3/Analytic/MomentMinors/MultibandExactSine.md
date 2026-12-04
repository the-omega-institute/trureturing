# Exact sine weights for the multiband symbol

## Abstract

Exact sine lag weights sharpen the finite-probe symbol bound for every higher band.

**Theorem 1.1 (The lower bound with exact sine lag weights).**

Lean statement: `D5/S3/Analytic/MomentMinors/MultibandExactSine.symbol_lower_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/MultibandExactSine.symbol_lower_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a nonzero complex square-integrable generator essentially supported in an interval shorter than the positive band period. Assume that the Hermitian band kernel has positive semidefinite Gram matrices for all real probe tuples at order n, which exceeds the band radius. The consecutive lattice section is then positive semidefinite.

Test this section with the normalized sine vector modulated by the unit phase at each site. For an offset j, the product-to-sum identity yields a constant term and a finite cosine sum. The cosine sum is centered at π. The same calculation at offset zero gives squared mass (n+1)/2. Dividing each sine product sum by that mass gives the weight ρₙ,ⱼ.

Regrouping the phase-modulated quadratic form gives the symbol with the jth band weighted by ρₙ,ⱼ. Removing that weight can lower its real paired contribution by at most twice the deficit 1−ρₙ,ⱼ times the modulus of the jth coefficient. The point process application still requires a spectral occupation bounded by one almost everywhere and the local trace-class condition.

**Theorem 1.2 (A strict improvement for nonzero higher bands).**

Lean statement: `D5/S3/Analytic/MomentMinors/MultibandExactSine.exact_error_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/MultibandExactSine.exact_error_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The consecutive difference of the padded sine vector and its one-step translate differ at a boundary coordinate. The parallelogram identity therefore makes the squared displacement across two steps strictly less than four times the first squared displacement. Appending single steps propagates the strict triangle estimate to every offset at least two.

The first-lag weight is cos(π/(n+1)), so its error coefficient agrees with the quadratic bound. The new total deficit is nonnegative and at most the earlier error. The inequality is strict exactly when a higher-lag coefficient has positive modulus. An empty band sum gives zero in both estimates.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/MultibandExactSine.exact_error_comparison`
- Truth anchor: `D5/S3/Analytic/MomentMinors/MultibandExactSine.symbol_lower_exact`
- Dependency: [D5/S3/Analytic/MomentMinors/MultibandSymbolLowerBound](MultibandSymbolLowerBound.md)

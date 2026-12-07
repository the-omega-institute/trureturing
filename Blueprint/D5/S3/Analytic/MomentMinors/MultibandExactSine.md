# Exact sine weights for the multiband symbol

## Abstract

Exact sine lag weights sharpen the finite-probe symbol bound for every higher band.

**Theorem 1.1 (The lower bound with exact sine lag weights).**

Lean statement: `D5/S3/Analytic/MomentMinors/MultibandExactSine.symbol_lower_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/MultibandExactSine.symbol_lower_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let q and n be natural numbers with q < n. Let u be a complex square-integrable generator of positive squared L² norm, zero almost everywhere outside [b, b+w], where w < L and L > 0. Take complex coefficients a_d indexed by integers d with a_d = 0 for |d| > q and a_{−d} the complex conjugate of a_d. Assume the corresponding Gram matrix is positive semidefinite for every tuple of n real probes.

Set θ = π/(n+1). For 0 ≤ j < n the exact lag weight ρₙ,ⱼ equals [(n−j) cos(jθ) + sin((j+1)θ)/sin θ]/(n+1). For every complex z with |z| = 1, the full symbol Re(a₀) + 2 ∑_{j=1}^q Re(a_j z^j) is at least −2 ∑_{j=1}^q (1−ρₙ,ⱼ)|a_j|.

The consecutive lattice section is positive semidefinite. Test it with the normalized sine vector modulated by z^i at each site i. For an offset j, the product-to-sum identity yields a constant term and a finite cosine sum. The cosine sum is centered at π. The same calculation at offset zero gives squared mass (n+1)/2. Dividing each sine product sum by that mass gives the weight ρₙ,ⱼ.

Regrouping the phase-modulated quadratic form gives the symbol with the jth band weighted by ρₙ,ⱼ. Removing that weight can lower its real paired contribution by at most twice the deficit 1−ρₙ,ⱼ times the modulus of the jth coefficient. The point process application still requires a spectral occupation bounded by one almost everywhere and the local trace-class condition.

**Theorem 1.2 (A strict improvement for nonzero higher bands).**

Lean statement: `D5/S3/Analytic/MomentMinors/MultibandExactSine.exact_error_comparison`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/MomentMinors/MultibandExactSine.exact_error_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let q and n be natural numbers with q < n. For arbitrary complex coefficients a_d indexed by integers, the exact error 2 ∑_{j=1}^q (1−ρₙ,ⱼ)|a_j| is nonnegative and at most the quadratic error 2(1−cos θ) ∑_{j=1}^q j²|a_j|, where θ = π/(n+1). The inequality between the errors is strict exactly when a_j is nonzero for some 2 ≤ j ≤ q. An empty band sum gives zero in both errors.

The consecutive difference of the padded sine vector and its one-step translate differ at a boundary coordinate. The parallelogram identity therefore makes the squared displacement across two steps strictly less than four times the first squared displacement. Appending single steps propagates the strict triangle estimate to each offset 2 ≤ j < n.

The first-lag weight is cos(π/(n+1)), so its error coefficient agrees with the quadratic bound. Each higher lag contributes a strict decrease when its coefficient has positive modulus.

## References

- Truth anchor: `D5/S3/Analytic/MomentMinors/MultibandExactSine.exact_error_comparison`
- Truth anchor: `D5/S3/Analytic/MomentMinors/MultibandExactSine.symbol_lower_exact`
- Dependency: [D5/S3/Analytic/MomentMinors/MultibandSymbolLowerBound](MultibandSymbolLowerBound.md)

# The squared Mellin error of a Riesz cutoff

## Abstract

The squared Mellin error of a Riesz cutoff

**Theorem 1.1 (Fixed damping gives an integrable squared error with cutoff decay).**

Lean statement: `D5/S3/Weil/Analytic/NymanRieszMellinError.riesz_mellin_error`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Analytic/NymanRieszMellinError.riesz_mellin_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Luis Báez-Duarte (2002). *A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis*. URL: <https://arxiv.org/abs/math/0202141v2>.

*Commentary.*

Suppose zeta has no zeros to the right of the critical line away from its pole. Fix damping e in (0, 1/4] and a shift b in (0, e). On the line 1/2 + e + it, subtract the reciprocal zeta value from the first-order Riesz-weighted Möbius sum up to X. Multiply this difference by ζ(s)/s at s = 1/2 − e + it. The squared norm is integrable over real t, and its integral is at most K X^(-2b) with one K > 0 for all real X ≥ 1.

On the right line, the zeta growth bound at large heights extends across a compact segment that avoids the pole. Reflection and the lower bound for the left-line denominator give the global multiplier estimate. Using height exponent 1/16 in each of the right-line zeta bound and the Riesz cutoff bound gives a squared majorant proportional to (1 + |t|)^(-5/4), including e = 1/4.

The constant can depend on e and b. The estimate is in Mellin variables. A norm bound for the finite dilation sums also needs their Mellin identity and the hypotheses of Mellin–Plancherel.

## References

- Truth anchor: `D5/S3/Weil/Analytic/NymanRieszMellinError.riesz_mellin_error`
- Dependency: [D5/S3/Weil/Analytic/NymanDampedMobiusRiesz](NymanDampedMobiusRiesz.md)
- Dependency: [D5/S3/Weil/Analytic/NymanZetaReflectionBound](NymanZetaReflectionBound.md)
- Dependency: [D5/S3/Weil/ZetaPntBounds/MobiusBoundaryClusterExclusion](../ZetaPntBounds/MobiusBoundaryClusterExclusion.md)

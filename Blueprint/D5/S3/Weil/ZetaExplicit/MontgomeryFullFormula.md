# The shifted exponential test and the full zero sum

## Abstract

The full Montgomery zero sum has an exact Weil formula.

**Theorem 1.1 (The explicit formula with the two log-prime evaluations).**

Lean statement: `D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula.full_montgomery_explicit_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula.full_montgomery_explicit_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Siegfred Alan C. Baluyot; Daniel Alan Goldston; Ade Irma Suriajaya; Caroline L. Turnage-Butterbaugh (2024). *An unconditional Montgomery theorem for pair correlation of zeros of the Riemann zeta-function*. DOI: [10.4064/aa230612-20-3](https://doi.org/10.4064/aa230612-20-3). URL: <https://arxiv.org/abs/2306.04799>.

*Commentary.*

Take x ≥ 1 and a real height t. The test is exp(−|u − log x|) exp(−itu), with Fourier convention ∫ k(u) exp(iru) du. The frozen riemannHypothesis in D5.S3.Zeros.GRH gives the real ordinate γ as the spectral parameter of each nontrivial zeta zero. Its contribution to the zero sum is 2 exp(i(γ − t) log x)/(1 + (γ − t)²) times its analytic multiplicity.

The sum equals the two Fourier evaluations at ±i/2, minus both log-prime sums, plus the Gamma integral with factor 1/(2π). The positive log-prime sum has coefficient Λ(n) min(n/x, x/n)/√n and phase exp(−it log n). The reflected sum has coefficient Λ(n)/(x n√n) and phase exp(it log n). Both prime series and the zero series converge absolutely. The Gamma integrand is integrable.

To approximate exp(−|v|), subtract its translates by ±R divided by exp(R) + exp(−R). The tails cancel for |v| ≥ R. Smoothing with a normalized compact bump preserves an exponential envelope and yields a Fourier majorant of order (1 + r²)⁻¹ at each fixed height t. The two envelopes give dominated convergence on the zero, prime, pole and Gamma terms of the compactly supported Weil formula.

Lemma 1 of Baluyot, Goldston, Suriajaya and Turnage-Butterbaugh groups the reflected prime series and Archimedean terms into estimates. The equality here retains those terms explicitly. A uniform mean-square bound on the arithmetic side is a further estimate.`D5/S3/Weil/ZetaExplicit/Main``D5/S3/Zeros/GRH`

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/MontgomeryFullFormula.full_montgomery_explicit_formula`
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
- Narrative reference: [D5/S3/Weil/ZetaExplicit/Main](Main.md)
- Narrative reference: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)

# Square Resonance Tail

## Abstract

Weighted square resonance tails

**Theorem 1.1 (Uniform tail bound for square resonances).**

Lean statement: `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/SquareResonanceTail.sum_squareResonance_rpow_tail_le`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/SquareResonanceTail.sum_squareResonance_rpow_tail_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ γ < 2σ − 1 there is a constant C > 0 depending only on σ and γ. For any real Y > 0 and finite set S of naturals at least Y, the sum of (nm)^(−σ) over ordered pairs in S × S for which nm or 2nm is a square is at most C Y^(−γ).

Put τ = σ − γ/2. The two cutoffs give (nm)^(−γ/2) ≤ Y^(−γ). For k ∈ {1, 2}, when knm is a square, write kn = ℓ r² and m = ℓ s² using the squarefree part of kn. Each chosen triple determines the original pair for fixed k. Summing the resulting weights is bounded by k^τ times a product of three convergent series with exponent −2τ.

## References

- Truth anchor: `D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/SquareResonanceTail.sum_squareResonance_rpow_tail_le`

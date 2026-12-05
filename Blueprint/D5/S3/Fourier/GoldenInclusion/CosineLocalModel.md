# A local model for the golden cosine translation defect

## Abstract

A coercive directional seminorm and a quadratic Taylor bound give two windows for the golden cosine translation error.

**Definition 1.1 (Directional seminorm of the phase function).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosineDirectionalNorm`

*Formalization.* `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosineDirectionalNorm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Michał Przybylski (2026). *The Golden Quadruple: Four Reals Whose Differences Form a Geometric Progression, Rigidity of the Golden Ratio, and a Bohr Almost Periodic Cosine Sum*. DOI: [10.48550/arXiv.2611.00973](https://doi.org/10.48550/arXiv.2611.00973). URL: <https://arxiv.org/html/2611.00973v3#Thmquestion3>.

*Commentary.*

The seminorm D(h) is the supremum over the torus of the absolute directional derivative in the real displacement h. Proposition 6.8 gives the first-order norm in the second phase direction from the Fibonacci shifts. For arbitrary h, two selected phases give a positive lower bound proportional to the maximum norm of h.

**Theorem 1.2 (Uniform quadratic error for real phase lifts).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosineDefect_taylor_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosineDefect_taylor_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real displacement h, the absolute difference between the torus displacement defect and D(h) is at most 96π²‖h‖² in the maximum norm. The pointwise Taylor bound is uniform over the two phases, so it passes to the suprema.

**Theorem 1.3 (Two return windows for real almost periods).**

Lean statement: `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosine_transverse_window_sandwich`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosine_transverse_window_sandwich` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The transverse minimum κ = min over real s of D(s,φs+1) is positive and attained at some s₀. There are constants A,B,ε₀ > 0. For 0 < ε < ε₀ and integer n, put δ = φn − round(φn). If |δ| ≤ ε/κ − Bε², the shift τ = n+s₀δ has uniform translation error at most ε, |τ − n| ≤ Aε, and round τ = n.

Every real shift τ with uniform error at most ε has |τ − n| ≤ Aε and |φn − round(φn)| ≤ ε/κ + Bε² for n = round τ. The periodic defect and directional seminorm satisfy the hypotheses of the general transverse window theorem.

## References

- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosineDefect_taylor_bound`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosineDirectionalNorm`
- Truth anchor: `D5/S3/Fourier/GoldenInclusion/CosineLocalModel.cosine_transverse_window_sandwich`
- Dependency: [D5/S3/Fourier/GoldenInclusion/CosineTranslation](CosineTranslation.md)
- Dependency: [D5/S3/Fourier/GoldenInclusion/TransverseWindow](TransverseWindow.md)

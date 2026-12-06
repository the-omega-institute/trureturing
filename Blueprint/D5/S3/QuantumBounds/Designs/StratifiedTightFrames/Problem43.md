# Eventual existence of stratified unit norm tight frames

## Abstract

For every N ≥ D > 1, one positive threshold works for both real and complex stratified unit norm tight frames.

**Definition 1.1 (The vector conditions of Definition 3.2).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.Definition32`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.Definition32` (`✓ std3`).

*Citation.* W. J. Brinkley, M. Fickus, J. Jasper and D. G. Mixon (2026). *Incoherent filter banks*. DOI: [10.48550/arXiv.2610.05302](https://doi.org/10.48550/arXiv.2610.05302). URL: <https://arxiv.org/abs/2610.05302v1>.

*Commentary.*

Definition 3.2 (printed p. 9) uses R > 0 layers and N > 0 vector labels in dimension D > 0. Each layer has unit vectors and a positive tight frame bound for the sum of squared analysis coefficients. One nonnegative constant is the mean squared absolute inner product for every ordered pair of distinct labels. The coordinate representation uses the same Fin R and Fin N labels for both fields.

**Theorem 1.2 (A common threshold over the real and complex fields).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.result`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.result` (`✓ std3`). ∎

*Resolves.* `Problems/brinkley-fickus-jasper-mixon-2026-suntf-problem-43` (proved) by `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"brinkley-fickus-jasper-mixon-2026-suntf-problem-43","declaration_gid":"D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* W. J. Brinkley, M. Fickus, J. Jasper and D. G. Mixon (2026). *Incoherent filter banks*. DOI: [10.48550/arXiv.2610.05302](https://doi.org/10.48550/arXiv.2610.05302). URL: <https://arxiv.org/abs/2610.05302v1>.

*Commentary.*

Problem 4.3 of Incoherent filter banks (arXiv:2610.05302v1, printed p. 24) asks whether, for either field 𝕜 = ℝ or ℂ and every pair of integers N ≥ D > 1, there is a positive integer threshold R𝕜(D,N) such that a SUNTF over 𝕜 of dimension D with N labels and R layers exists for every integer R ≥ R𝕜(D,N).

For all natural numbers D and N with 1 < D ≤ N, there exists a natural number R₀ > 0 such that for every natural number R ≥ R₀ and each field 𝕜 ∈ {ℝ, ℂ}, there exists a family φ𝕜 indexed by r ∈ Fin R and i ∈ Fin N with values in 𝕜ᴰ. For every r, the vectors φ𝕜(r,i) have norm one for all i, and there is a real cᵣ > 0 such that for every x ∈ 𝕜ᴰ, the sum over i of |⟨φ𝕜(r,i), x⟩|² equals cᵣ ‖x‖². For every i,j ∈ Fin N with i ≠ j, the mean over r of |⟨φ𝕜(r,i), φ𝕜(r,j)⟩|² is the same nonnegative value (N − D)/(D(N − 1)) from Theorem 4.1(a), printed p. 21. The same R₀ works for both fields.

Repeating an orthonormal basis or regular simplex gives threshold one when N equals D or D + 1. In the half range D ≤ N − D, real Givens rotations balance the column energies of orthonormal rows. A real UNTF of size N − D and an orthonormal basis give a compact, path-connected family of N-vector frames invariant under relabeling. Every permutation orbit of the centered squared Gram entries sums to zero. The finite list of orbits of a spanning family supplies a zero-sum design at each sufficiently large count via continuous rounding and the sphere obstruction. The Naimark complement covers the remaining dimensions at the same layer count. Entrywise complexification preserves the unit norm tight synthesis equations and the squared Gram entries. The column identities then supply the vector conditions in both fields.

Cahill, Mixon and Strawn, Connectivity and irreducibility of algebraic varieties of finite unit norm tight frames, Theorems 1.1–1.2, and Kane, Small designs for path-connected spaces and path-connected homogeneous spaces, Theorem 4, give a separate quantitative route. Row-sum relations imply that max(1, (binomial(N,2) − N − 1) N! + 1) suffices in the general case. The Lean theorem certifies the existential threshold using the compact invariant family and continuous rounding.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.Definition32`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.result`
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Assembly](Assembly.md)
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Boundary](Boundary.md)

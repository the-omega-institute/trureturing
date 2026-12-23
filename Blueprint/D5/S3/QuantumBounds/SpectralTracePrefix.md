# Spectral Trace Deficit and Feedback Prefix

## Abstract

A sharp spectral trace inequality bounds the product along a finite feedback prefix.

For a normalized spectrum, a sum of squares bounds the ratio of the trace to the trace of the square. Along a finite sequence of matrices, this ratio controls each interior factor in the product of inverse losses.

**Theorem 1.1 (The trace deficit is a sum of squares).**

$$\begin{aligned}M=\frac{1+\sqrt{d}}{2},\quad q=\frac{1}{2M}\\M \operatorname{tr}(A^{2})-\operatorname{tr}(A)=M \sum_{i\neq r} (\lambda_{i}-q)^{2}\\\operatorname{tr}(A)\leq M \operatorname{tr}(A^{2})\\\operatorname{tr}(A)=M \operatorname{tr}(A^{2}) \Leftrightarrow \forall i\neq r, \lambda_{i}=q\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/SpectralTracePrefix.matrix_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a real Hermitian matrix on a finite index set of size d, and choose an eigenvalue index r with λᵣ = 1. The trace and the trace of the matrix square are the sums of the eigenvalues and their squares, respectively, with multiplicity.

For each eigenvalue other than the selected entry, completing the square in Mλᵢ² − λᵢ fixes q = 1/(2M) and adds 1/(4M) to that summand. The selected entry contributes M − 1 to the deficit. Matching it to the d − 1 added constants gives 4M(M − 1) = d − 1, whose positive root is M = (1 + √d)/2. This gives the exact identity.

Since M is positive, the deficit is nonnegative and vanishes exactly when every eigenvalue at an index other than r equals q. The spectrum with the selected entry 1 and all other entries q attains the ratio M, so the constant is sharp even for spectra in [0, 1].

**Theorem 1.2 (The finite prefix product telescopes).**

$$\begin{aligned}s_{0}>0,\quad \ell_{i} t_{i+1}=s_{i}\quad (0\leq i<n)\\s_{0} \prod_{0\leq i<n} \ell_{i}^{-1}=t_{n} \prod_{1\leq i<n} \frac{t_{i}}{s_{i}}\leq d M^{n-1}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/SpectralTracePrefix.matrix_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a prefix of n = k + 1 real Hermitian d × d matrices, written A₁ through Aₙ. Each spectrum lies in [0, 1] and has a chosen eigenvalue equal to 1. Set tᵢ = tr(Aᵢ) for 1 ≤ i ≤ n and sᵢ = tr(Aᵢ²) for 1 ≤ i < n. The theorem takes an arbitrary positive initial scalar s₀. The matrix Aᵢ here is the matrix at index i − 1 in the Lean family.

Index the loss factors from zero and assume ℓᵢ tᵢ₊₁ = sᵢ for 0 ≤ i < n. The interior traces of the squares are positive because they include the square of the unit eigenvalue. Thus ℓᵢ⁻¹ = tᵢ₊₁/sᵢ. Cancelling s₀ and pairing the interior numerators and denominators leaves the terminal trace tₙ. Each interior ratio lies in [0, M] by spectral nonnegativity and the trace inequality. The d terminal eigenvalues are each at most one, giving tₙ ≤ d. The interior product is 1 when n = 1.

In the feedback calculation, let B be the nonzero real input frame and take s₀ = tr(BBᵀ)/x₀², where x₀ is the operator norm of B. This equals x₀⁻² for a Frobenius-unit B. At positive steps write Aᵢ = Pᵢ/xᵢ, where Pᵢ is the nonzero positive semidefinite frame before normalization and xᵢ is its operator norm. The loss ℓᵢ = xᵢ₊₁/xᵢ² gives ℓᵢ tᵢ₊₁ = sᵢ because the retention map preserves the trace of the preceding Gram matrix. Symmetry identifies that Gram matrix with Pᵢ² for i ≥ 1.

The product bound holds for each fixed prefix satisfying the trace relations. The stopped-protocol expected copy cost also requires the analytic perturbation estimate and an exact preparation and retry argument on the sampled histories.

## References

- Truth anchor: `D5/S3/QuantumBounds/SpectralTracePrefix.matrix_deficit`
- Truth anchor: `D5/S3/QuantumBounds/SpectralTracePrefix.matrix_prefix`

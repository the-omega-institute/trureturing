# Unital qubit weighted ellipsoid optimality

## Abstract

The maximally mixed qubit state minimizes the weighted ellipsoid bound for every unital qubit channel.

**Definition 1.1 (Complex two-by-two qubit operator space).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.QubitMatrix`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.QubitMatrix` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Complex two-by-two matrices representing linear operators on a single qubit.

**Definition 1.2 (Qubit quantum channels).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.Channel`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.Channel` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Completely positive trace-preserving linear maps from two-by-two complex matrices to two-by-two complex matrices.

**Definition 1.3 (Full-rank qubit reference states).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.ReferenceState`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.ReferenceState` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Density matrices on a single qubit whose underlying two-by-two matrix is strictly positive definite, without restricting the eigenbasis.

**Definition 1.4 (Underlying matrix of a reference state).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.stateMatrix`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.stateMatrix` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Extracts the two-by-two complex matrix from a full-rank qubit density state.

**Definition 1.5 (Real Hilbert-Schmidt pairing).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsInner`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsInner` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Takes the real part of the trace of the matrix product, agreeing with the real Hilbert-Schmidt inner product on Hermitian operators.

**Definition 1.6 (Matrix action of a qubit channel).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.applyChannel`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.applyChannel` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Evaluates a qubit quantum channel on a two-by-two complex matrix via the C*-matrix equivalence.

**Definition 1.7 (Unitality of a qubit channel).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.IsUnital`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.IsUnital` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

A qubit channel is unital when its matrix action fixes the two-by-two identity matrix.

**Definition 1.8 (Normalized Pauli basis).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.pauliHS`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.pauliHS` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

The four Hermitian Pauli matrices I, X, Y, Z scaled by one over the square root of two, forming a Hilbert-Schmidt orthonormal basis.

**Definition 1.9 (Pauli-basis matrix representation).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsMatrix`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsMatrix` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Matrix entries of a Hermiticity-preserving map in the normalized Pauli basis, embedded as real entries in four-by-four complex matrices.

**Definition 1.10 (Three-by-three Bloch action).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.blochMatrix`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.blochMatrix` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

The lower three-by-three real block of the Pauli-basis matrix of a qubit channel.

**Definition 1.11 (Functional-calculus real powers).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.statePower`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.statePower` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Real powers of a positive definite matrix via the continuous functional calculus.

**Definition 1.12 (Quarter-power whitening congruence).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.phi`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.phi` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Left and right multiplication by the minus-one-quarter power of a reference state, mapping the weighted Euclidean structure isometrically to Hilbert-Schmidt space.

**Definition 1.13 (Half-power weight congruence).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weight`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weight` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Left and right multiplication by the minus-one-half power of a reference state, defining the weighted inner product.

**Definition 1.14 (Reference-weighted inner product).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedInner`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedInner` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

The real Hilbert-Schmidt pairing of the first matrix with the weight congruence of the second.

**Definition 1.15 (Hilbert-Schmidt adjoint of a channel).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsAdjoint`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsAdjoint` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

The Hilbert-Schmidt adjoint of a qubit channel expanded in the normalized Pauli basis.

**Definition 1.16 (Reference-weighted adjoint).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedAdjoint`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedAdjoint` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Composition of the Hilbert-Schmidt adjoint with the reference weight congruence.

**Definition 1.17 (Sorted Bloch singular values).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.blochSingular`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.blochSingular` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

The three decreasing singular values of the complexified three-by-three Bloch matrix of a qubit channel.

**Definition 1.18 (Ordinary channel singular-value list).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.ordinarySingular`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.ordinarySingular` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

The four-tuple starting with one followed by the three decreasing Bloch singular values.

**Definition 1.19 (Reference-weighted channel singular values).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedSingular`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedSingular` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

The four decreasing singular values of the Pauli-basis matrix of the whitened channel phi(sigma) comp N.

**Definition 1.20 (Maximally mixed qubit state).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.mixed`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.mixed` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

One half times the two-by-two identity matrix.

**Definition 1.21 (Extended base-two logarithm).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.log2`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.log2` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Maps positive real numbers to their base-two logarithm in EReal and nonpositive values to bottom.

**Definition 1.22 (Weighted singular-value power sum).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.powerSum`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.powerSum` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Sum of the t-th powers of the four reference-weighted singular values of a channel.

**Definition 1.23 (Exponent infimum at fixed reference state).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.stateInf`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.stateInf` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Extended-real infimum over all strictly positive real exponents t of the base-two logarithm of the weighted power sum.

**Definition 1.24 (Joint reference-state and exponent infimum).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.jointInf`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.jointInf` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Extended-real infimum of stateInf over all full-rank qubit reference states.

**Definition 1.25 (Maximally mixed scaled-sum infimum).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.scaledInf`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.scaledInf` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Extended-real infimum over strictly positive t of log2(2^(t/2) * sum_a ordinarySingular(N, a)^t).

**Definition 1.26 (Shifted Bloch singular-value infimum).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.shiftedInf`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.shiftedInf` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Extended-real infimum over strictly positive t of t/2 + log2(1 + s_1^t + s_2^t + s_3^t).

**Definition 1.27 (Unital qubit weighted ellipsoid optimality statement).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.claim`

*Formalization.* `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.claim` (`✓ std3`).

*Citation.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

Asserts for every unital qubit quantum channel that jointInf equals stateInf at the maximally mixed state, which equals scaledInf and shiftedInf.

**Theorem 1.28 (Maximally mixed optimality for unital qubit weighted ellipsoid bounds).**

Lean statement: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result` (`✓ std3`). ∎

*Resolves.* `Problems/singh-2026-unital-qubit-ellipsoid-optimality` (proved) by `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"singh-2026-unital-qubit-ellipsoid-optimality","declaration_gid":"D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Satvik Singh (2026). *Gaussian mean width strong converse bound on the classical identification capacity of quantum channels*. URL: <https://arxiv.org/abs/2606.05032>.

*Commentary.*

In the normalized Pauli basis, the qubit spin-flip adjugate X -> Tr(X) I - X is represented by the diagonal unitary matrix J = diag(1, -1, -1, -1). Because every unital trace-preserving qubit channel commutes with the spin flip, its Pauli matrix M satisfies M J = J M and has block form diag(1, T). For any full-rank trace-one qubit density state sigma, the two-by-two adjugate identity implies that the Hermitian Pauli matrix P of the quarter-power congruence satisfies P J P = c J with c = (det sigma)^(-1/2) >= 2 by AM-GM on the two eigenvalues of sigma. Multiplying yields (P M)* (J (P M) J*) = c M* M for arbitrary (including rank-deficient) M. Applying Horn weak log-majorization to this product and using unitary invariance of singular values under conjugation by J gives the power-sum bound sum_a s_a(N, sigma)^t >= c^(t/2) sum_a s_a(M)^t >= 2^(t/2) sum_a s_a(M)^t = powerSum N mixed t for every t > 0. The block structure diag(1, T) identifies sum_a s_a(M)^t with 1 + s_1^t + s_2^t + s_3^t > 0, and monotonicity of the extended base-two logarithm and infima yields jointInf N = stateInf N mixed = scaledInf N = shiftedInf N.

## References

- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.Channel`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.IsUnital`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.QubitMatrix`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.ReferenceState`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.applyChannel`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.blochMatrix`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.blochSingular`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.claim`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsAdjoint`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsInner`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.hsMatrix`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.jointInf`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.log2`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.mixed`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.ordinarySingular`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.pauliHS`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.phi`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.powerSum`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.result`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.scaledInf`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.shiftedInf`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.stateInf`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.stateMatrix`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.statePower`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weight`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedAdjoint`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedInner`
- Truth anchor: `D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality.weightedSingular`
- Dependency: [D5/S3/Quantum/Foundation/FiniteStateChannel](../Quantum/Foundation/FiniteStateChannel.md)
- Dependency: [D5/S3/Quantum/Information/Pauli/PauliMatrix](../Quantum/Information/Pauli/PauliMatrix.md)
- Dependency: [D5/S3/Quantum/Schatten/CompoundMatrices](../Quantum/Schatten/CompoundMatrices.md)
- Dependency: [D5/S3/Quantum/Schatten/PowerMajorization](../Quantum/Schatten/PowerMajorization.md)
- Dependency: [D5/S3/Quantum/Schatten/SingularValueOrder](../Quantum/Schatten/SingularValueOrder.md)

# Partial transpose and fixed-heat negativity

## Abstract

The partial-transpose spectrum and the attainable negativity at fixed heat for a one-qubit bath.

**Definition 1.1 (Bath Bloch radius).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.bathBlochRadius`

*Formalization.* `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.bathBlochRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a joint state ρ, let Y be twice its bath marginal minus the identity. The radius b is the square root of the sum of the squared real upper-left entry of Y and the squared modulus of its upper-right entry. For a qubit density matrix the eigenvalues of Y are b and −b.

**Theorem 1.2 (Four partial-transpose eigenvalues).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.partialTranspose_spectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.partialTranspose_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chi-Sheng Niu and Robert B. Griffiths (1999). *Two-qubit copying machine for economical quantum eavesdropping*. DOI: [10.1103/PhysRevA.60.2764](https://doi.org/10.1103/PhysRevA.60.2764). URL: <https://arxiv.org/abs/quant-ph/9810008v2>.

*Commentary.*

Write the joint matrix as ρ = (1−r)I₄/4 + rP/2 for a rank-two orthogonal projection P. Suppose its system marginal is diag((1+s)/2, (1−s)/2). For b the radius of its actual bath marginal, the four eigenvalues after bath transpose are (1 ± √(r²+4sb))/4 and (1 ± √(r²−4sb))/4, counted with multiplicity.

Center the joint matrix as X = 4ρ−I₄. Conjugating the centered partial transpose by a bath Pauli matrix gives K = 2s Z ⊗ I₂−X. The 2-by-2 adjugate identity and X² = r²I₄ give K² = r²I₄−4s Z ⊗ Y and tr K = tr K³ = 0. The first four traces fix the characteristic polynomial, including repeated or zero roots. The Niu–Griffiths subspace form also leads to the spectrum by diagonalizing two blocks.

**Theorem 1.3 (Negativity from the two marginal biases).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.negativity_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.negativity_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Frank Verstraete, Koenraad Audenaert and Bart De Moor (2001). *Maximally entangled mixed states of two qubits*. DOI: [10.1103/PhysRevA.64.012316](https://doi.org/10.1103/PhysRevA.64.012316). URL: <https://arxiv.org/abs/quant-ph/0011110v2>.

*Commentary.*

For 0 ≤ r ≤ 1 and s ≥ 0, the doubled-spectrum state is physical and its negativity equals max(0, √(r²+4sb)−1)/4. The other square root is at most one, so the only potentially negative eigenvalue is (1−√(r²+4sb))/4.

Verstraete, Audenaert and De Moor optimize entanglement over the full fixed-spectrum orbit. This formula evaluates each output with the prescribed system marginal.

**Theorem 1.4 (Exact bath-radius interval at fixed heat).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.bathBlochRadius_heat_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.bathBlochRadius_heat_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sergey Bravyi (2004). *Requirements for compatibility between local and multipartite quantum states*. DOI: [10.48550/arXiv.quant-ph/0301014](https://doi.org/10.48550/arXiv.quant-ph/0301014). URL: <https://arxiv.org/abs/quant-ph/0301014v2>.

*Commentary.*

For 0 ≤ s ≤ r and gap Δ > 0, let t = r−2Q/Δ be the signed bias measured along the bath energy axis. An output with heat Q and bath radius b is attainable exactly when |t| ≤ b ≤ r−s. The upper bound follows by aligning the bath marginal and using the heat interval in `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.unitary_heat_iff`.

For the converse, use `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.signed_bias_witness` to realize system bias s and diagonal bath bias b. A local bath rotation then puts the energy-axis component at t and preserves both the system marginal and bath radius. When b is zero, the prescribed component is zero and the diagonal witness suffices.

**Theorem 1.5 (Exact negativity interval at fixed heat).**

Lean statement: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.negativity_heat_range`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.negativity_heat_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take 0 ≤ s ≤ r ≤ 1 and heat Q in the attainable interval [Δs/2, Δ(r−s/2)] for Δ > 0. Put f(b) = max(0, √(r²+4sb)−1)/4. The exact attainable negativity set is the closed interval [f(|r−2Q/Δ|), f(r−s)]. Every intermediate value is attained because f is continuous and nondecreasing on the available bath-radius interval.

For r = 1, s = 1/2 and Q = Δ/2, the same heat and target admit both zero negativity and negativity (√2−1)/4.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.signed_bias_witness`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathHeatOptimality.unitary_heat_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.bathBlochRadius`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.bathBlochRadius_heat_iff`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.negativity_eq`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.negativity_heat_range`
- Truth anchor: `D5/S3/Quantum/Decoherence/QubitBathPartialTransposeSpectrum.partialTranspose_spectrum`
- Dependency: [D5/S3/Quantum/Decoherence/QubitBathHeatOptimality](QubitBathHeatOptimality.md)
- Dependency: [D5/S3/Quantum/Entanglement/AbsolutePPT/Bipartite](../Entanglement/AbsolutePPT/Bipartite.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteHermitianTraceDuality](../Foundation/FiniteHermitianTraceDuality.md)
- Dependency: [D5/S3/Quantum/Information/PartialTrace/Isometries](../Information/PartialTrace/Isometries.md)
- Dependency: [D5/S3/QuantumBounds/NegativityReductionInclusionRefutation](../../QuantumBounds/NegativityReductionInclusionRefutation.md)

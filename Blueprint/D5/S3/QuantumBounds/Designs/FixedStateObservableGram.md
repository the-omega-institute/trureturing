# Fixed-State Observable Gram Forms

## Abstract

The centered GNS pairing supplies both Gram forms at a finite density state.

**Theorem 1.1 (Covariance, commutator and the null space).**

$$\begin{aligned}\operatorname{pairing}\left(\rho, A, B\right)=\operatorname{Tr}\left(\operatorname{adjoint}\left(\operatorname{gnsVector}\left(\rho, A\right)\right)\operatorname{gnsVector}\left(\rho, B\right)\right)\\\operatorname{Tr}\left(\operatorname{densityMatrix}\left(\rho\right)(AB-BA)\right)=2i\operatorname{Im}\left(\operatorname{pairing}\left(\rho, A, B\right)\right)\\\operatorname{Re}\left(\operatorname{pairing}\left(\rho, A, A\right)\right)=\Vert\operatorname{gnsVector}\left(\rho, A\right)\Vert^{2}\\\operatorname{Re}\left(\operatorname{pairing}\left(\rho, A, A\right)\right)=0 \Leftrightarrow \operatorname{gnsVector}\left(\rho, A\right)=0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateObservableGram.fixed_state_gram_identities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Center a Hermitian observable by subtracting its state expectation times the identity. Multiplication by the positive square root of the density matrix then gives its GNS vector. Cyclicity of trace identifies the weighted cross pairing with its Hilbert–Schmidt pairing. The expected commutator is twice the imaginary unit times the imaginary part of that pairing. Zero variance is equivalent to a zero GNS vector.

**Theorem 1.2 (The joint Gram matrix).**

$$\begin{aligned}\operatorname{Z}\left(i, j\right)=\operatorname{Tr}\left(\operatorname{adjoint}\left(\operatorname{gnsVector}\left(\rho, \operatorname{A}\left(i\right)\right)\right)\operatorname{gnsVector}\left(\rho, \operatorname{A}\left(j\right)\right)\right)\\\operatorname{covariance}\left(\rho, A\right)=\operatorname{map}\left(Z, Re\right) \land \operatorname{alternating}\left(\rho, A\right)=\operatorname{map}\left(Z, Im\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/FixedStateObservableGram.fixed_state_joint_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any family of Hermitian observables at the same state, the covariance and alternating matrices are the entrywise real and imaginary parts of its centered GNS Gram matrix.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateObservableGram.fixed_state_gram_identities`
- Truth anchor: `D5/S3/QuantumBounds/Designs/FixedStateObservableGram.fixed_state_joint_gram`
- Dependency: [D5/S3/Quantum/Divergence/QuantumRelativeEntropyDefectComposition](../../Quantum/Divergence/QuantumRelativeEntropyDefectComposition.md)
- Dependency: [D5/S3/Quantum/GNSMatrix](../../Quantum/GNSMatrix.md)

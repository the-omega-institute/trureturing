# An operator cap forces a spectral entropy floor

## Abstract

Scalar caps and actual extended spectral entropy.

**Theorem 1.1 (Normalized spectral entropy under a scalar cap).**

$$\forall H \in CompleteComplexHilbertSpace, rho \in \operatorname{Reference}\left(H\right), c \in Real,\; \left(\operatorname{realTrace}\left(rho\right) = 1 \land \left(0 < c \land \left(c \le 1 \land \operatorname{operator}\left(rho\right) \le \operatorname{complexSmul}\left(c, identity\right)\right)\right)\right) \Rightarrow \operatorname{ofReal}\left(\operatorname{negate}\left(\operatorname{log}\left(c\right)\right)\right) \le \operatorname{spectralEntropy}\left(rho\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/SpectralEntropyCap.operator_cap_entropy_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let H be an arbitrary complete complex Hilbert space. Reference H consists of positive trace-class contractions. realTrace is the real part of the native trace; operator is the original bounded operator. Suppose its trace is one and it is bounded above by c times the identity, with 0<c<=1.

The complete native eigenbasis includes the entire kernel. Its eigenvalues lambda are nonnegative, sum unconditionally to one, and are at most c. For positive lambda, monotonicity of the logarithm gives -lambda log lambda >= -lambda log c. At lambda=0 both sides are zero.

Sum this inequality in the extended nonnegative reals. The lower series equals -log c because the eigenvalues have total mass one. The upper series is the actual spectral entropy. No finite-entropy, positive spectral gap, separability or finite-dimensional assumption enters the argument. Natural logarithms are used.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/SpectralEntropyCap.operator_cap_entropy_lower`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/SpectralEnergy](SpectralEnergy.md)

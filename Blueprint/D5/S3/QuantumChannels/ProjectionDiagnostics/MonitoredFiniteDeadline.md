# Certain monitored return by a fixed deadline

## Abstract

Certain return by a finite probe deadline forces a phased orthonormal cycle.

Let U be a unitary on a finite-dimensional complex inner product space, let v be a unit vector, and let N be any natural deadline. Write S(n) for the actual monitored survival after n probes and d for the complex dimension of the forward cyclic space spanned by v and its unitary iterates. Write O(d) for orthonormality of the family of iterates with indices from zero through d minus one.

**Theorem 1.1 (The phased cycle criterion and its survival law).**

$$0<d \land \left(\left(\operatorname{S}\left(N\right) = 0 \Leftrightarrow \left(d\le N \land \left(\operatorname{O}\left(d\right) \land \left(\exists z \in \mathbb{C},\; \left\lVert z \right\rVert = 1 \land U^{d}v = zv\right)\right)\right)\right) \land \left(\operatorname{S}\left(N\right) = 0 \Rightarrow \left(\forall n \in \mathbb{N},\; \left(n<d \Rightarrow \operatorname{S}\left(n\right) = 1\right) \land \left(d\le n \Rightarrow \operatorname{S}\left(n\right) = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredFiniteDeadline.survival_zero_iff_phased_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* F. Alberto Grunbaum, Luis Velazquez, Albert H. Werner, Reinhard F. Werner (2013). *Recurrence for discrete time unitary evolutions*. URL: <https://arxiv.org/abs/1202.3903v3>.

*Commentary.*

For a positive lag, the inner product of two monitored vectors before the simultaneous index shift minus the inner product after it equals the product of their return amplitudes, conjugating the first. Summing over all probes through N leaves zero because the initial vector is orthogonal to every positive-index survivor and the vector at N has vanished. Conservation supplies a nonzero amplitude. If the first and last nonzero amplitudes occurred at different indices, the lag between them would isolate their nonzero product in this zero sum.

The unitary iterates agree with the monitored history before the single return. They are orthonormal by unitarity and orthogonality to the initial vector. The closing phase makes their span invariant. The span is therefore the forward cyclic space, even when the ambient space is larger. Conversely, the orthonormal segment leaves the unitary history unaltered until the phased return, when projection makes the survivor zero.

The survival law and stepwise conservation give all first-return mass at d. Zero probes leave survival equal to one. A one-probe cycle is allowed, and the closing phase has modulus one.

Grünbaum, Velázquez, Werner, and Werner characterize the same deterministic clock spectrally in section 5 after equation (55). The fixed-deadline criterion here follows directly from the vector history.

## References

- Truth anchor: `D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredFiniteDeadline.survival_zero_iff_phased_cycle`
- Dependency: [D5/S3/QuantumChannels/ProjectionDiagnostics/CyclicMonitoredContraction](CyclicMonitoredContraction.md)
- Narrative reference: [D5/S3/QuantumChannels/ProjectionDiagnostics/CyclicMonitoredContraction](CyclicMonitoredContraction.md)
- Narrative reference: [D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredReturnConservation](MonitoredReturnConservation.md)

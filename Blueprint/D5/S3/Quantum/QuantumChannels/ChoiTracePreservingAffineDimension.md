# The affine dimension of the Hermitian Choi trace constraint

## Abstract

The output partial trace imposes an affine constraint on Hermitian Choi matrices. Its identity fiber represents the trace-preserving constraint.

**Definition 1.1 (The output partial trace).**

$$\forall a: Type, (\forall b: Type, ((\operatorname{Fintype}\left(b\right)) \Rightarrow ((\operatorname{hermitianOutputTrace}\left(a, b\right) \in \operatorname{RealLinearMaps}\left(\operatorname{HermitianMatrix}\left(b \times a\right), \operatorname{HermitianMatrix}\left(a\right)\right)) \land (\forall X: \operatorname{HermitianMatrix}\left(b \times a\right), (\operatorname{hermitianOutputTrace}\left(a, b, X\right) = \operatorname{traceLeft}\left(X\right))))))$$

*Formalization.* `D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.hermitianOutputTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The row and column tensor factors are output then input. The sum over the matched output indices preserves adjoints and is real-linear.

**Theorem 1.2 (Dimension and translation of every fiber).**

$$\forall a: Type, (\forall b: Type, (((\operatorname{Fintype}\left(a\right)) \land ((\operatorname{Fintype}\left(b\right)) \land (\operatorname{Nonempty}\left(b\right)))) \Rightarrow (\forall Y: \operatorname{HermitianMatrix}\left(a\right), (\operatorname{dimReal}\left(\operatorname{ker}\left(\operatorname{hermitianOutputTrace}\left(a, b\right)\right)\right) = (\Vert b \Vert\Vert a \Vert)^{2}-\Vert a \Vert^{2} \land \exists X_{0}: \operatorname{HermitianMatrix}\left(b \times a\right), \operatorname{hermitianOutputTrace}\left(a, b\right)\left(X_{0}\right) = Y \land \operatorname{fiber}\left(\operatorname{hermitianOutputTrace}\left(a, b\right), Y\right) = \operatorname{SetRange}\left(\lambda h: \operatorname{ker}\left(\operatorname{hermitianOutputTrace}\left(a, b\right)\right) \mapsto (X_{0}+\operatorname{val}\left(h\right))\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.partial_trace_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take finite input and output index sets a and b, with b nonempty. Tensor with a rank-one diagonal projector on b to lift any Hermitian target Y. Real rank-nullity uses the existing Hermitian dimension theorem after reindexing. Subtract any lift X0 of Y to identify the fiber with the kernel K of the output partial trace T.

**Theorem 1.3 (The identity marginal and trace preservation).**

$$\forall a: Type, (\forall b: Type, (((\operatorname{Fintype}\left(a\right)) \land ((\operatorname{Fintype}\left(b\right)) \land (\operatorname{DecidableEq}\left(a\right)))) \Rightarrow (\forall F: \operatorname{MatrixMap}\left(a, b, \mathbb{C}\right), (\operatorname{traceLeft}\left(\operatorname{Choi}\left(F\right)\right) = \operatorname{identity}\left(a\right) \Leftrightarrow \forall X: \operatorname{Matrix}\left(a, a, \mathbb{C}\right), (\operatorname{trace}\left(\operatorname{apply}\left(F, X\right)\right) = \operatorname{trace}\left(X\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.choi_partial_trace_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each input matrix unit, the corresponding marginal entry is the trace of its image. The matrix units span the input matrix space, so their trace equations imply trace preservation for every input. Conversely, trace preservation implies those entrywise equations.

**Theorem 1.4 (Affine space of trace-preserving Hermitian Choi matrices).**

$$\forall a: Type, (\forall b: Type, (((\operatorname{Fintype}\left(a\right)) \land ((\operatorname{Fintype}\left(b\right)) \land ((\operatorname{Nonempty}\left(b\right)) \land (\operatorname{DecidableEq}\left(a\right))))) \Rightarrow ((\operatorname{dimReal}\left(\operatorname{ker}\left(\operatorname{hermitianOutputTrace}\left(a, b\right)\right)\right) = (\Vert b \Vert\Vert a \Vert)^{2}-\Vert a \Vert^{2}) \land (\exists X_{0}: \operatorname{HermitianMatrix}\left(b \times a\right), (\left\{\exists F: \operatorname{MatrixMap}\left(a, b, \mathbb{C}\right), ((\operatorname{Choi}\left(F\right) = \operatorname{val}\left(J\right)) \land (\forall X: \operatorname{Matrix}\left(a, a, \mathbb{C}\right), (\operatorname{trace}\left(\operatorname{apply}\left(F, X\right)\right) = \operatorname{trace}\left(X\right)))) \mid J \in \operatorname{HermitianMatrix}\left(b \times a\right)\right\} = \operatorname{SetRange}\left(\lambda h: \operatorname{ker}\left(\operatorname{hermitianOutputTrace}\left(a, b\right)\right) \mapsto (X_{0}+\operatorname{val}\left(h\right))\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.trace_preserving_choi_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the fiber theorem at the identity. The identity marginal criterion identifies its elements with trace-preserving maps. Every Hermitian matrix in that fiber has a corresponding matrix map, by the explicit inverse Choi sum evaluated on matrix units.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.choi_partial_trace_eq_one_iff`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.hermitianOutputTrace`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.partial_trace_fiber`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/ChoiTracePreservingAffineDimension.trace_preserving_choi_fiber`
- Dependency: [D5/S3/Quantum/Entanglement/BipartiteSectorDecomposition](../Entanglement/BipartiteSectorDecomposition.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../Foundation/FiniteKrausRepresentation.md)

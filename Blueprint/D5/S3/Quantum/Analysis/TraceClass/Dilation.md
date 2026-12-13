# Trace norm of the self-adjoint dilation

## Abstract

The trace norm of the self-adjoint dilation counts both absolute-value blocks.

**Theorem 1.1 (Taking the trace-class adjoint preserves the norm).**

Lean statement: `D5/S3/Quantum/Analysis/TraceClass/Dilation.traceClassAdjoint_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/Dilation.traceClassAdjoint_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace-class adjoint is a continuous real-linear map. Its norm formula applies the trace-norm equality for bounded operators. The Cauchy phase-field proof applies this map inside the alias series and the cell-symbol phase pair uses its pointwise action.

**Theorem 1.2 (Trace-class membership and exact doubling).**

$$\forall H: \operatorname{CompleteComplexHilbertSpace}, \forall Y: \operatorname{BoundedComplexOperator}(H), \operatorname{IsTraceClass}(Y) \Rightarrow \exists hD \in \operatorname{IsTraceClass}(\operatorname{dilation}(Y)),\; \left\lVert \operatorname{dilation}(Y) \right\rVert_{1} = 2 \left\lVert Y \right\rVert_{1}.$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/TraceClass/Dilation.traceClass_dilation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The space H is any complete complex Hilbert space, including the zero space. The existing dilation acts on the Hilbert sum of two copies of H. It sends (x, y) to (Y* y, Y x) for every trace-class bounded operator Y.

The polar factorization writes the adjoint as the absolute value of Y times the adjoint of a contraction. The trace-ideal bound gives one inequality for the adjoint norm. Applying it to the adjoint gives equality. The absolute value of the dilation has the absolute values of Y and Y* on its diagonal. The two copies of a Hilbert basis give a summable family whose sum is the sum of the two equal trace norms.

In the half-cell coordinates of the large-spacing Cauchy-window proof, take Y to be the Hankel compression H_R multiplied by the unit scalar exp(iθ). Its adjoint is the upper-right corner. The existing traceNorm_smul identity removes the unit phase from the norm, and this theorem counts both blocks to give twice the trace norm of H_R. [Books #9889, Section 3](https://github.com/the-omega-institute/trureturing-books/issues/9889#issuecomment-7615546344). Source SHA-256: 28acd5e23084e5dbf0c19c8d515e5e2cdcb88d7bc64a10f0674073d0f7673c7f.

Bandeira, Boedihardjo, and van Handel derive the spectral set symmetry for the same dilation with the corners interchanged. The trace-norm calculation here uses the summable diagonals to count multiplicities. [Matrix concentration inequalities and free probability, Lemma 4.9 and Eq. (4.3)](https://web.math.princeton.edu/~rvan/mconcfree-230228.pdf#page=28).

## References

- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/Dilation.traceClassAdjoint_norm`
- Truth anchor: `D5/S3/Quantum/Analysis/TraceClass/Dilation.traceClass_dilation`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/CCRAbsoluteValueHS](../NullConeGravity/CCRAbsoluteValueHS.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/FiniteBlocks](FiniteBlocks.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/IdealNorm](IdealNorm.md)

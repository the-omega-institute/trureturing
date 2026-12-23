# Algebra of a pure-state qubit pair

## Abstract

Derive the squared and mixed products of two pure-state qubit coordinates.

**Theorem 1.1 (Traces, squares, and anticommutation).**

$$\forall x \in \operatorname{Fin}\left(2\right) \to \mathbb{C},\; \forall y \in \operatorname{Fin}\left(2\right) \to \mathbb{C},\; \operatorname{dotProduct}\left(\operatorname{star}\left(x\right), x\right) = 1 \Rightarrow \left(\operatorname{dotProduct}\left(\operatorname{star}\left(y\right), y\right) = 1 \Rightarrow \left(\operatorname{trace}\left(\operatorname{rankOneDensity}\left(x\right) - \operatorname{rankOneDensity}\left(y\right)\right) = 0 \land \left(\operatorname{trace}\left(\operatorname{rankOneDensity}\left(x\right) + \operatorname{rankOneDensity}\left(y\right) - 1\right) = 0 \land \left(\left(\operatorname{rankOneDensity}\left(x\right) - \operatorname{rankOneDensity}\left(y\right)\right) \cdot \left(\operatorname{rankOneDensity}\left(x\right) - \operatorname{rankOneDensity}\left(y\right)\right) = \operatorname{smul}\left(\operatorname{ofReal}\left(1 - \operatorname{re}\left(\operatorname{trace}\left(\operatorname{rankOneDensity}\left(x\right) \cdot \operatorname{rankOneDensity}\left(y\right)\right)\right)\right), 1\right) \land \left(\left(\operatorname{rankOneDensity}\left(x\right) + \operatorname{rankOneDensity}\left(y\right) - 1\right) \cdot \left(\operatorname{rankOneDensity}\left(x\right) + \operatorname{rankOneDensity}\left(y\right) - 1\right) = \operatorname{smul}\left(\operatorname{ofReal}\left(1 - \left(1 - \operatorname{re}\left(\operatorname{trace}\left(\operatorname{rankOneDensity}\left(x\right) \cdot \operatorname{rankOneDensity}\left(y\right)\right)\right)\right)\right), 1\right) \land \left(\operatorname{rankOneDensity}\left(x\right) - \operatorname{rankOneDensity}\left(y\right)\right) \cdot \left(\operatorname{rankOneDensity}\left(x\right) + \operatorname{rankOneDensity}\left(y\right) - 1\right) = \operatorname{neg}\left(\left(\operatorname{rankOneDensity}\left(x\right) + \operatorname{rankOneDensity}\left(y\right) - 1\right) \cdot \left(\operatorname{rankOneDensity}\left(x\right) - \operatorname{rankOneDensity}\left(y\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Pure.qubit_state_algebra` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The density of a ket is its outer product with its conjugate. For unit kets these densities are idempotent with trace one. The trace overlap is the squared norm of their inner product, hence real and between zero and one by the two-coordinate Lagrange identity.

The difference and the centered sum have trace zero. QubitWeightedCommutator.traceless_square gives each square as half its trace times the identity. The trace equalities identify those coefficients as the infidelity and one minus the infidelity, respectively. In the sum of the two mixed products, idempotence cancels both squared densities against the terms involving the identity.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Pure.qubit_state_algebra`
- Dependency: [D5/S3/Quantum/Foundation/QubitWeightedCommutator](../../../Quantum/Foundation/QubitWeightedCommutator.md)
- Dependency: [D5/S3/Quantum/PureState/PureStateHandshake](../../../Quantum/PureState/PureStateHandshake.md)

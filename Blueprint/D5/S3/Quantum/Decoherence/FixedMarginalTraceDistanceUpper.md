# Upper estimates for fixed-marginal trace distance

## Abstract

Upper estimates for distance to a pure environment reset with the system marginal retained.

**Theorem 1.1 (Upper bound for the actual-marginal distance).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; (\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)) \Rightarrow \operatorname{distance}\left(a, X\right) \le \frac{\operatorname{leakage}\left(a, X\right) + \operatorname{sqrt}\left(4 \cdot \operatorname{leakage}\left(a, X\right) - 3 \cdot \operatorname{leakage}\left(a, X\right) \cdot \operatorname{leakage}\left(a, X\right)\right)}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceUpper.general_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a pure state the subtraction of the retained compression has a two-dimensional Hermitian block with trace equal to leakage and determinant equal to minus the product of leakage and retained mass. Spectral decomposition and the weighted square-root inequality extend the norm bound to mixed states. The remaining comparison term is positive with trace equal to the leakage. The projection estimate is the projection case of Regula, Lami, and Datta, Tight relations and equivalences between smooth relative entropies, Lemma 6, equation (56), arXiv:2501.12447v5.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceUpper.general_upper_bound`
- Dependency: [D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance](FixedMarginalTraceDistance.md)
- Dependency: [D5/S3/Quantum/Entanglement/ConicalDesignConcurrenceComparability](../Entanglement/ConicalDesignConcurrenceComparability.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteHermitianTraceDuality](../Foundation/FiniteHermitianTraceDuality.md)

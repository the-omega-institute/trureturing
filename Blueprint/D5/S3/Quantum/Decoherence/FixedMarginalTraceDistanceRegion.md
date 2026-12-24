# Exact fixed-marginal trace-distance regions

## Abstract

Exact jointly attainable leakage and distance for a fixed unit environment reference.

**Theorem 1.1 (Square-root upper bound in a scalar system).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; (\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)) \Rightarrow \left((\operatorname{Subsingleton}\left(S\right)) \Rightarrow \operatorname{distance}\left(a, X\right) \le \operatorname{sqrt}\left(\operatorname{leakage}\left(a, X\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion.scalar_system_upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the system is one-dimensional the comparison reduces to the prescribed rank-one environment projector. The pure-state trace-norm bound and concavity of the square root give the estimate for all density states.

**Theorem 1.2 (Exact region in a scalar system).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, e \in \mathbb{R}, d \in \mathbb{R},\; (\left(\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)\right) \land \left(\left(\operatorname{Nonempty}\left(S\right) \land \operatorname{Subsingleton}\left(S\right)\right) \land \operatorname{Nontrivial}\left(E\right)\right)) \Rightarrow \left((\exists X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; \operatorname{leakage}\left(a, X\right) = e \land \operatorname{distance}\left(a, X\right) = d) \Leftrightarrow (0 \le e \land \left(e \le 1 \land \left(e \le d \land d \le \operatorname{sqrt}\left(e\right)\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion.scalar_system_region` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In two orthonormal environment directions the witness has populations one minus the leakage and the leakage. Its real off-diagonal entry has square equal to distance squared minus leakage squared.

**Theorem 1.3 (Exact region with at least two system and environment directions).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, e \in \mathbb{R}, d \in \mathbb{R},\; (\left(\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)\right) \land \left(\operatorname{Nontrivial}\left(S\right) \land \operatorname{Nontrivial}\left(E\right)\right)) \Rightarrow \left((\exists X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; \operatorname{leakage}\left(a, X\right) = e \land \operatorname{distance}\left(a, X\right) = d) \Leftrightarrow (0 \le e \land \left(e \le 1 \land \left(e \le d \land d \le \frac{e + \operatorname{sqrt}\left(4 \cdot e - 3 \cdot e \cdot e\right)}{2}\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion.nontrivial_system_region` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose distinct system labels for the retained and escaped directions. Their environment vectors are orthogonal, so the system marginal has no cross term. The comparison adds a negative eigenvalue equal to minus the leakage on the retained environment direction of the escaped system label.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion.nontrivial_system_region`
- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion.scalar_system_region`
- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceRegion.scalar_system_upper_bound`
- Dependency: [D5/S3/Quantum/Decoherence/FixedMarginalTraceDistanceUpper](FixedMarginalTraceDistanceUpper.md)
- Dependency: [D5/S3/Quantum/ProcessReconstruction/PureDistance](../ProcessReconstruction/PureDistance.md)

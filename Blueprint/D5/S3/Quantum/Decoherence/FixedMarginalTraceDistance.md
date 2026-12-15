# Trace distance under fixed-marginal environment reset

## Abstract

Distance to a prescribed pure environment state with the actual system marginal retained.

**Theorem 1.1 (Leakage and the lower distance endpoint).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; (\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)) \Rightarrow \left(0 \le \operatorname{leakage}\left(a, X\right) \land \left(\operatorname{leakage}\left(a, X\right) \le 1 \land \left(\operatorname{leakage}\left(a, X\right) \le \operatorname{distance}\left(a, X\right) \land \left((\operatorname{distance}\left(a, X\right) = \operatorname{leakage}\left(a, X\right)) \Leftrightarrow (\operatorname{retained}\left(a\right) \cdot \operatorname{matrix}\left(X\right) \cdot (1 - \operatorname{retained}\left(a\right)) = 0)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.lower_endpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The comparison density is the product of the actual system marginal and the projector onto the prescribed environment vector. The gap between distance and leakage is the positive Jordan mass on the retained support plus the negative Jordan mass on its complement.

**Theorem 1.2 (Zero and complete leakage).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; (\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)) \Rightarrow \left((\operatorname{leakage}\left(a, X\right) = 0 \lor \operatorname{leakage}\left(a, X\right) = 1) \Rightarrow \operatorname{distance}\left(a, X\right) = \operatorname{leakage}\left(a, X\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.distance_at_leakage_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At zero leakage the complementary projection annihilates the density. At complete leakage the lower bound meets the unit upper bound for distances between densities.

**Theorem 1.3 (One-dimensional environment).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; (\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)) \Rightarrow \left((\operatorname{Subsingleton}\left(E\right)) \Rightarrow \left(\operatorname{leakage}\left(a, X\right) = 0 \land \operatorname{distance}\left(a, X\right) = 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.singleton_environment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The prescribed vector spans the environment. Every joint density has zero leakage and zero distance to its reset.

**Theorem 1.4 (Attainment in a one-dimensional environment).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, e \in \mathbb{R}, d \in \mathbb{R},\; (\left(\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)\right) \land \left(\operatorname{Nonempty}\left(S\right) \land \operatorname{Subsingleton}\left(E\right)\right)) \Rightarrow \left((\exists X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; \operatorname{leakage}\left(a, X\right) = e \land \operatorname{distance}\left(a, X\right) = d) \Leftrightarrow (e = 0 \land d = 0)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.singleton_environment_region` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A retained product direction gives a joint density in every nonempty system. Its leakage and distance are both zero, the only coordinates in this dimension regime.

**Theorem 1.5 (Attainment of the lower distance endpoint).**

$$\forall S \in Type, E \in Type, a \in E \to \mathbb{C}, e \in \mathbb{R},\; (\left(\left(\left(\operatorname{Fintype}\left(S\right) \land \operatorname{Fintype}\left(E\right)\right) \land \left(\operatorname{DecidableEq}\left(S\right) \land \operatorname{DecidableEq}\left(E\right)\right)\right) \land \operatorname{UnitVector}\left(a\right)\right) \land \left(\operatorname{Nonempty}\left(S\right) \land \operatorname{Nontrivial}\left(E\right)\right)) \Rightarrow \left((\exists X \in \operatorname{DensityState}\left(\operatorname{Product}\left(S, E\right)\right),\; \operatorname{leakage}\left(a, X\right) = e \land \operatorname{distance}\left(a, X\right) = e) \Leftrightarrow (0 \le e \land e \le 1)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.lower_endpoint_attainable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every leakage in the closed unit interval, choose an environment vector orthogonal to the reference vector. A mixture of the two projectors with the specified weights and a fixed pure system factor has zero retained-to-escaped coherence.

## References

- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.distance_at_leakage_endpoints`
- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.lower_endpoint`
- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.lower_endpoint_attainable`
- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.singleton_environment`
- Truth anchor: `D5/S3/Quantum/Decoherence/FixedMarginalTraceDistance.singleton_environment_region`
- Dependency: [D5/S3/Quantum/Decoherence/LabelResetSupport](LabelResetSupport.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteHermitianTraceDuality](../Foundation/FiniteHermitianTraceDuality.md)

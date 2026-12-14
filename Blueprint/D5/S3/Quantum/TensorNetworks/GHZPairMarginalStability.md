# Weighted pair-marginal stability of the constant-word support

## Abstract

The least and greatest cut costs determine the full region of energy, leakage, and distance.

**Theorem 1.1 (Weighted disagreement is a cut expectation).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_pairMarginals`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_pairMarginals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the computational-basis measurement of a canonical density on a finite qubit chain. Each increasing pair contributes its nonnegative weight when the retained letters differ. Summing over the discarded letters in the literal partial trace gives the pair probability. Summing over the pairs gives the expected cut cost of the measured word.

**Theorem 1.2 (Nontrivial cut extrema exist).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_cutExtrema`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_cutExtrema` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two sites suffice for a nonconstant word. The nonconstant words form a nonempty finite set, so the two extremal cut costs are attained.

**Theorem 1.3 (Zero disagreement gives componentwise constant support).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A word has zero cut cost exactly when it is constant on each connected component of the graph of positive weights. Nonnegative summands force every other population to vanish. Positivity forces its whole row and column to vanish as well.

**Theorem 1.4 (Energy bounds at fixed leakage).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Constant words have zero cut cost. Each other word has cut cost between the minimum and maximum nontrivial cut costs. Weighting these inequalities by the word populations gives the two energy bounds.

**Theorem 1.5 (Leakage is a lower bound on distance).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.leakage_le_traceDistance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.leakage_le_traceDistance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The supported comparison contributes no population outside the constant words. On these labels the diagonal difference is bounded by the diagonal of its positive part. The difference has trace zero, so that positive part has trace equal to the trace distance.

**Theorem 1.6 (Square root of leakage bounds the distance).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_supported_traceDistance_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_supported_traceDistance_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Project the purified state onto the constant-word support on the system factor and normalize. In the span of the two orthogonal components, the pure-state difference has trace norm twice the square root of the escaping mass. Partial trace contracts this distance. At zero leakage the input is supported and at unit leakage the bound is one.

**Theorem 1.7 (The support face admits a nearest density).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_nearestDistance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_nearestDistance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The supported face is the compact physical fiber obtained by setting the excluded rows to zero. The continuous trace distance takes its minimum on this nonempty face.

**Theorem 1.8 (Exact joint region of disagreement, leakage, and distance).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exact_joint_region`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exact_joint_region` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write m and M for the least and greatest nontrivial cut costs. The attainable coordinates have leakage q between zero and one, energy e between mq and Mq, and distance d between q and the square root of q. For positive q, choose an escaping vector with cut expectation e/q using the two cut extrema. Give its plane with a constant word populations 1 minus q and q, and coherence equal to the square root of d squared minus q squared. The block is positive because its determinant is q minus d squared. A positive trace-preserving compression to the plane maps each supported comparison to its constant basis state, which is at distance d from the block. At q equal to zero, a constant word realizes the origin.

**Theorem 1.9 (Sharp leakage and trace-distance budgets).**

Lean statement: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.sharp_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.sharp_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative budget ε, the maximum leakage p is one when the least nontrivial cut cost m is zero. For positive m it is the minimum of one and ε/m. The same input attains the largest nearest trace distance, which is the square root of p.

## References

- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_bounds`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_pairMarginals`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.disagreement_eq_zero_iff`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exact_joint_region`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_cutExtrema`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_nearestDistance`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.exists_supported_traceDistance_le`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.leakage_le_traceDistance`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability.sharp_budget`
- Dependency: [D5/S3/Quantum/Divergence/FaithfulConditionalGap](../Divergence/FaithfulConditionalGap.md)
- Dependency: [D5/S3/Quantum/Entanglement/ConicalDesignConcurrenceComparability](../Entanglement/ConicalDesignConcurrenceComparability.md)
- Dependency: [D5/S3/Quantum/Fibers/PhysicalFiber](../Fibers/PhysicalFiber.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteDensityPurification](../Foundation/FiniteDensityPurification.md)
- Dependency: [D5/S3/Quantum/TensorNetworks/OpenBoundaryMPSNoiseInstability](OpenBoundaryMPSNoiseInstability.md)

# Observation, Participation, and Uniqueness of Extensive Descent

## Abstract

Separate the canonical rule's two exact conditions and identify every monotone extensive realizer.

**Theorem 1.1 (Independent necessary and sufficient conditions).**

$$\begin{aligned}(\operatorname{Local}\left(N, R_{b,J}\right) \Leftrightarrow \operatorname{ObservationSupport}\left(b, J, N\right)) \land\\(\operatorname{Realizes}\left(b, J, R_{b,J}\right) \Leftrightarrow \operatorname{AdmissibleParticipation}\left(b, J\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservationUniqueness.canonical_conditions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use arbitrary block map b, participating relation J and observation family N as in ExtensiveObservation. The canonical rule is local exactly when ObservationSupport holds: at a site whose target has no empty participating block, observe the site itself and every site in every other participating block. No observation is needed at a target with an empty participating block, whose output is constantly true.

Necessity follows from pairs changing a single bit. When no participating block is empty, lighting only the queried site forces its canonical output to change from false to true. For a site q in another participating block, light that entire block except q, then fill q. The canonical target-site bit changes even when exact coarse realization is impossible. Sufficiency follows from agreement on the prescribed observations.

Exact commutation is equivalent to AdmissibleParticipation, meaning that every target has an empty participating block or participates in its own update. With universal observation sets locality always holds, so the earlier joint criterion gives this exact commutation condition. For a nonempty target without any participant, for example, the canonical rule is the identity, which is local for self-observation but does not realize the constantly false coarse output.

**Theorem 1.2 (Uniqueness of monotone extensive exact realization).**

$$\begin{aligned}(\forall T, \operatorname{Realizes}\left(b, J, T\right) \land \operatorname{Extensive}\left(T\right) \land \operatorname{Monotone}\left(T\right) \Rightarrow T = R_{b,J}) \land\\(\operatorname{UniqueMonotoneExtensiveLocalRealizer}\left(b, J, N\right) \Leftrightarrow \operatorname{Support}\left(b, J, N\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservationUniqueness.unique_realizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical rule is the pointwise least among extensive maps satisfying the positive coarse implication. For an arbitrary monotone extensive exact commutor, consider an input for which the canonical bit at p is false. Its input bit is false and the target's coarse bit is false. Fill all other sites of the target block. Its original hole at p keeps the target nonfull, and no other block changes. The exact commutor must leave p unlit, since extensivity preserves the other lit target sites. Monotonicity forces p to be unlit on the original input as well.

This proves equality of every monotone extensive exact commutor with the canonical update, with no locality assumption on the comparison map. Consequently the original Support criterion is equivalent to unique existence of a local monotone extensive exact realizing rule. The statement remains valid for arbitrary site and block types.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservationUniqueness.canonical_conditions`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservationUniqueness.unique_realizer`
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservation](ExtensiveObservation.md)

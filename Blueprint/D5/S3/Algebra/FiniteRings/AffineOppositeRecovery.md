# Recovery of Opposite Coordinatewise Affine Compositions

## Abstract

Determine exactly when observations recover both opposite compositions of coordinatewise affine maps.

Let K be a field and I an arbitrary index type. Each factor is a family of scalar affine maps, which induces a self-map of the product K^I. Both factors can be constant, coincide, or be noninvertible. The ordered target is the forward and reverse compositions. Equality of the coordinate families is equality of the induced product maps: evaluate on constant input vectors to recover every scalar coordinate map.

**Definition 1.1 (Coordinatewise affine family).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Family`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Family` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each index choose an affine self-map of the scalar line.

**Definition 1.2 (Ordered factors).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Factors`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Factors` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An ordered pair of such coordinate families, with no additional restriction.

**Definition 1.3 (Point evaluation).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.evaluate`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.evaluate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the coordinate map to the corresponding input coordinate, returning the entire vector.

**Definition 1.4 (The two compositions).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.target`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.target` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The target consists of the coordinatewise forward composition B after A, followed by the reverse composition A after B. The scalar compositions at each index have the same multiplier by the simultaneous affine composition compatibility theorem.

**Definition 1.5 (Fixed observation sets).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.fixedRead`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.fixedRead` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a set S of forward evaluation points and a set T of reverse evaluation points, record all forward responses indexed by S and all reverse responses indexed by T.

**Definition 1.6 (Coordinate coverage).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Covers`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Covers` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both S and T are nonempty. For every coordinate there are two points in S differing on that coordinate, or there are two points in T differing on it. The choice of order may vary with the coordinate.

**Theorem 1.7 (Exact recovery from arbitrary fixed sets).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.fixed_recovery_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.fixed_recovery_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A deterministic recovery function defined on the entire record type exists if and only if the coordinate index type is empty or the two sets satisfy coordinate coverage. S and T need not be finite.

If two factor pairs have the same record, the two observed values at a varying coordinate identify the common multiplier there. A value from each of the nonempty sets then determines each translation, so the recovery criterion applies. If one set is empty, two pairs of constant maps can agree on the observed order and differ on the other. If neither set varies on some coordinate, compare the identity pair with a pair writing the two observed constants on that coordinate and acting as identity elsewhere. The records coincide and the targets differ. These witnesses prove necessity. With no coordinate, the target type has exactly one element.

**Definition 1.8 (Evaluation key).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Key`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Key` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A Boolean order selector and a product input. False selects the forward composition.

**Definition 1.9 (Evaluation response).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.answer`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.answer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Return the full vector obtained by evaluating the selected composition at the key's input.

**Definition 1.10 (Adaptive evaluation protocol).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Protocol`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Protocol` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use a deterministic passive protocol with evaluation keys and full-vector responses.

**Definition 1.11 (Evaluation transcript).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.observe`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.observe` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The passive transcript includes each queried key and its response in execution order.

**Theorem 1.12 (Exact worst-case query budget).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.adaptive_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.adaptive_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A universally correct deterministic passive protocol with at most n evaluations on every factor pair exists if and only if I is empty or n is at least three. In particular the fixed queries P(0), P(1), Q(0) suffice on every nonempty product.

The three fixed queries record both translations and the shared multiplier on every coordinate, by the fixed observation argument. For a two-query candidate, make the first response equal its input; the next key is now fixed by determinism. If there is no next key, or it selects the same order, use two constant-map pairs agreeing on the selected order and differing in the unseen order. If the next key selects the opposite order, compare the identity pair and a pair writing the respective input vectors as the two constant compositions. Their two transcripts agree, including any adaptive choice, and their targets differ. The budget forces termination after these equal responses. On an empty coordinate type the protocol may stop immediately.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Covers`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Factors`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Family`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Key`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.Protocol`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.adaptive_budget_iff`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.answer`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.evaluate`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.fixedRead`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.fixed_recovery_iff`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.observe`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeRecovery.target`
- Dependency: [D5/S3/Algebra/FiniteRings/AffineOppositeComposition](AffineOppositeComposition.md)
- Dependency: [D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound](../../ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound.md)
- Dependency: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion](../../ConceptDynamics/Restoration/TargetRecoveryCriterion.md)

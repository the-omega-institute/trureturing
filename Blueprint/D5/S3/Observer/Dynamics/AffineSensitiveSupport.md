# Sensitive coordinates under affine actions

## Abstract

Sensitive coordinates determine behavior under coordinatewise affine actions and classify stable readout kernels for families containing those actions.

**Theorem 1.1 (A one-action witness for each sensitive difference).**

Lean statement: `D5/S3/Observer/Dynamics/AffineSensitiveSupport.action_word_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Dynamics/AffineSensitiveSupport.action_word_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite coordinate set over any field and an arbitrary readout of the full product. A coordinate is sensitive if changing that coordinate alone can change the readout. Coordinatewise affine actions include constant updates. Two states agree on the sensitive coordinates exactly when their readouts agree after every single action, or equivalently after every finite action word.

If the states differ at a sensitive coordinate, interpolate their two entries to a pair that witnesses sensitivity and use constants elsewhere. If the states agree on the sensitive coordinates, each action preserves that agreement and the readout depends only on those coordinates.

**Theorem 1.2 (Stable readout kernels are coordinate projections).**

Lean statement: `D5/S3/Observer/Dynamics/AffineSensitiveSupport.stable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Dynamics/AffineSensitiveSupport.stable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a finite coordinate set over a field, let a family of transformations contain all the coordinatewise affine actions. Equality of readout is preserved by every member exactly when the readout is an injective relabeling of the sensitive projection and every member preserves the fibers of that projection. In particular this applies to transformation monoids.

Stability under the affine actions forces states with equal readouts to agree on their sensitive coordinates. Finiteness gives the reverse implication by connecting states through finitely many changes outside the sensitive coordinates. Each change leaves the readout fixed. Extending an assignment of the sensitive coordinates by zero elsewhere defines the relabeling. The coordinate projection has all such assignments in its image.

## References

- Truth anchor: `D5/S3/Observer/Dynamics/AffineSensitiveSupport.action_word_iff`
- Truth anchor: `D5/S3/Observer/Dynamics/AffineSensitiveSupport.stable_iff`
- Dependency: [D5/S3/ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery](../../ConceptDynamics/Coding/DecisionTrees/CoordinateAffineQuery.md)
- Dependency: [D5/S3/Observer/Separation/CapacitySensitiveSupport](../Separation/CapacitySensitiveSupport.md)
- Dependency: [D5/S3/ObserverMemory/Prediction/ControlledBehaviorUniversality](../../ObserverMemory/Prediction/ControlledBehaviorUniversality.md)

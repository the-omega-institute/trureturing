# Fixed replies preserving conditioned answers

## Abstract

A fixed reply can preserve every answer in a conditioned permutation fiber. The exact criterion at an unreserved address is that the available rows outnumber the attainable right colors.

**Theorem 1.1 (Exact criterion for a fixed reply).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationReplies.full_reply_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationReplies.full_reply_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a legal reference permutation on a finite carrier. Consider all legal permutations with the same first image, second image and demonstration color. The answer pair gives the left label of the second image and the right label at the third address. The left label is constant throughout this fiber.

Choose an address distinct from the second and third addresses. At the first address or the demonstration address, some fixed image retains every attainable answer pair. At any other address this is possible exactly when the available rows outnumber the colors they supply after excluding the fixed left label. The available rows exclude the reference images of the first, second and demonstration addresses, counted as a set.

Exchanging the current and reference demonstration images preserves every right label and fixes the first and second images. The available rows then give every attainable right color. When there is an excess row, one row can be spared for the chosen address while keeping a representative for each color. Prescribed-image extension within the available rows realizes both choices.

When the counts agree, all available rows have distinct admissible colors. A putative common reply fixes the right color at the chosen address even after normalization. That color would have to occur at the third address as well for one of the required answers, which contradicts distinctness of the available colors and injectivity of the permutation.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationReplies.full_reply_iff`
- Dependency: [D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery](ConditionedPermutationRecovery.md)

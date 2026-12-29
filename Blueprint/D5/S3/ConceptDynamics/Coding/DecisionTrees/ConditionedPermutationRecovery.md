# Conditional colors of one finite permutation

## Abstract

Under the stated fiber bounds, a determinate permutation forces a two-color cover of the residual rows. Forgetting the image at b gives exactly three legal answer labels and at most two determinate ones.

Fix label maps F and G on a finite n-point carrier. Choose distinct addresses a, b and c, and choose t different from c. A permutation p is legal when F(pa) differs from G(pt) and F(pb) differs from G(pc). A legal permutation is determinate when fixing pa, pb and the label G(pt) determines the answer G(pc) among all legal permutations. The bounds on single-color and two-color fibers are written additively in Lean.

**Theorem 1.1 (Determinate permutations and two-color covers).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.determinate_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.determinate_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume each two-color union under G contains at most n−3 points. Determinacy is equivalent to legality, t distinct from a and b, and the two G fibers for F(pb) and G(pc) covering exactly the complement of the three rows pa, pb and pt. Varying the answer while fixing those three images gives the cover, and the cap forces equality.

**Theorem 1.2 (Answers among legal permutations).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.legal_answers`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.legal_answers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Along with the G two-color bound, assume the F fibers at the two labels F(pb) and G(pb) each have size at most n−4. For a determinate p, fixing only pa and G(pt) gives exactly the three distinct possible labels F(pb), G(pc) and G(pb) among legal permutations.

**Theorem 1.3 (Answers among determinate permutations).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.determinate_answers`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.determinate_answers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two bounds on G suffice for the determinate answer set. At the same coarser observation the original answer G(pc) always occurs. The only additional answer is F(pb), and it occurs exactly when G(pb) equals G(pt) and F(pt) equals G(pc). Every determinately different answer exchanges the two images at b and t.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.determinate_answers`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.determinate_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.legal_answers`

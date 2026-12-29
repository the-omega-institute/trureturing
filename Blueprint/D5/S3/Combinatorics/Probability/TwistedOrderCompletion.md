# Exact compatible-target quotient and the twisted integral commuting-wedge group

## Abstract

TwistedOrderCompletion

**Definition 1.1 (The integral commuting wedge is the free pair table modulo the two multiplication-additivity relations and literal commuting pairs).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.wedgeSubgroup`

*Formalization.* `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.wedgeSubgroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use signed integer tables on group pairs, impose both argument additivity relations, and kill exactly the stipulated commuting generators. The quotient is a concrete integral presentation, not a rational linear approximation.

**Theorem 1.2 (The actual normalized two-order observation defect lifts through the integral commuting-wedge presentation).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualWedgeLift_wedge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualWedgeLift_wedge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

GlobalOrderDefect supplies multiplicative additivity in both variables and vanishing for actual commuting pairs. The finite pair-table moment therefore kills the generating subgroup and descends to its additive quotient, evaluating exactly at each wedge.

**Theorem 1.3 (The genuine twisted group product subtracts the integral wedge in its second component).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twisted_mul_s`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twisted_mul_s` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The group instance is constructed on pairs of group elements and wedge classes. Bilinearity proves associativity, identity and inversion follow from the killed diagonal and identity wedges. The source group need not be nilpotent.

**Theorem 1.4 (The abelianized twisted-group lift has exactly the wedge-valued product defect).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twistedU_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twistedU_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compute the product of the two zero-wedge lifts in the genuine twisted group. In its actual Mathlib abelianization the resulting additive defect is precisely the central wedge lift.

**Theorem 1.5 (The wedge expression defining the conjugacy-normalized potential is independent of the conjugator).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.wedge_conjugator_independent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.wedge_conjugator_independent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two conjugators with the same conjugation differ by an element commuting with the representative. Its wedge is zero, and wedge additivity/inversion give equality.

**Theorem 1.6 (The actual twisted abelianization supplies the exact normalized forward-minus-reverse product relation).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twisted_order_relation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twisted_order_relation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Class representatives are chosen on actual conjugacy classes, then explicit conjugators supply the normalized potential. Reversing product order is conjugation, so the potential difference equals the same wedge defect as the zero-wedge group lift.

**Theorem 1.7 (The twisted abelianization maps injectively into the actual paired-boundary observation quotient with an explicit left inverse).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualTwistedLift_left_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualTwistedLift_left_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Integrate the actual paired quotient defect to a homomorphism from the twisted group, descend through abelianization, and build a reverse additive moment killing both ordered bar boundaries. Evaluation on the zero-wedge lift and every integral wedge generator proves the left inverse.

**Theorem 1.8 (On equal conjugacy-class product readouts the actual universal observation moment factors through the twisted abelianization).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualTwistedLift_omega`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualTwistedLift_omega` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual potential differs from the explicit normalized potential only by a function of the chosen class representative. Equal conjugacy-class pushforwards make its weighted contributions cancel exactly.

**Theorem 1.9 (Complete literal signed four-face existence criterion for every finite group).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actual_face4_complete_twisted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actual_face4_complete_twisted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Common totals, equal conjugacy-class pushforwards of the two product tables, and zero twisted-abelianization moment are necessary and sufficient for a signed integer joint table in the actual four-slot anchored observation graph. There is no nonnegative claim.

**Theorem 1.10 (The compatible target subgroup is exactly the common-total and conjugacy-equality lattice).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.compatibleTarget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.compatibleTarget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel of the explicit additive constraint map is characterized by precisely these four classical marginal equalities. This is a literal finite integer table subgroup.

**Theorem 1.11 (The literal signed observation image equals the kernel of the twisted abelianization moment on the compatible target).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.target_range_eq_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.target_range_eq_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the compatible subgroup, apply the actual four-face completion equivalence. Thus the image/kernel equality is integral, not a dimension count or a necessary condition.

**Theorem 1.12 (Every twisted abelianization class is realized as an obstruction of a compatible target).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.targetOmega_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.targetOmega_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Identical two-product delta contrasts generate the source-group lift. Single reverse-product conjugate differences generate each wedge lift. Every integral quotient wedge is a signed combination of its pair generators, and source-group lifts together with wedge lifts generate the twisted abelianization.

**Definition 1.13 (Canonical additive equivalence of the compatible target modulo actual observation image with the explicit twisted-group abelianization).**

Lean statement: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.exactTargetQuotient`

*Formalization.* `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.exactTargetQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Combine the exact integral kernel/image equality with surjectivity via the additive first isomorphism theorem. This formalizes the arbitrary finite-group twisted presentation itself; further lower-central index formulas, classical exterior and Bogomolov identifications are separately written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualTwistedLift_left_inverse`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualTwistedLift_omega`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actualWedgeLift_wedge`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.actual_face4_complete_twisted`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.compatibleTarget_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.exactTargetQuotient`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.targetOmega_surjective`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.target_range_eq_kernel`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twistedU_defect`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twisted_mul_s`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.twisted_order_relation`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.wedgeSubgroup`
- Truth anchor: `D5/S3/Combinatorics/Probability/TwistedOrderCompletion.wedge_conjugator_independent`
- Dependency: [D5/S3/Combinatorics/Probability/GlobalOrderDefect](GlobalOrderDefect.md)

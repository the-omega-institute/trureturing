# Finite cyclic shear group and exact observer double-coset geometry

## Abstract

ShearObserverGroup

**Theorem 1.1 (The literal finite shear group has N cubed elements).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The group has three modular coordinates with the explicit shear term in the middle coordinate. The coordinate equivalence computes its exact cardinality for every nonzero modulus.

**Theorem 1.2 (Every shear-group commutator equals the explicit central alternating coordinate).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.commutator_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.commutator_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Direct multiplication and inversion give the middle-coordinate alternating form, with the other coordinates zero.

**Theorem 1.3 (The derived subgroup is central and its commutator with the group is trivial).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_third_commutator_trivial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_third_commutator_trivial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit alternating commutator is central for all elements. Subgroup closure gives the class-at-most-two commutator condition.

**Theorem 1.4 (The horizontal rotor has exact order N).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.rotor_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.rotor_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its integer powers act solely in the horizontal coordinate and exhaust the modular horizontal subgroup. The subgroup cardinality is exactly the modulus.

**Theorem 1.5 (The actual two-shift orbit fixes the shear coordinate and moves the middle coordinate by its cyclic residue subgroup).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_shiftOrbit_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_shiftOrbit_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The protected ShiftOrbit equivalence with cyclic double cosets is specialized to the horizontal rotor. The two horizontal powers give one free coordinate and one cyclic middle-coordinate displacement.

**Theorem 1.6 (The actual shear orbit has cardinal N times N divided by the gcd of N and its shear residue).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_orbit_card_gcd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_orbit_card_gcd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit equivalence between the actual orbit and the product of a modular horizontal coordinate with an additive cyclic subgroup gives the gcd formula.

**Theorem 1.7 (A positive divisor d of N gives actual observer orbit support cardinality N times d).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_support_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_support_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose the shear coordinate N/d, whose additive order is d. The actual protected orbitSupport Finset is equivalent to the orbit subtype, so its cardinal is precisely N d.

**Theorem 1.8 (The literal cyclic subgroup intersection in the denomination double coset has order N divided by d).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_intersection_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_intersection_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combine the protected actual double-coset cardinal product identity with rotor order N and orbit cardinal N d.

**Theorem 1.9 (Two anchors of a fixed denomination share an actual orbit exactly when their middle residues agree modulo N divided by d).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_residue_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_residue_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reduce the cyclic middle-coordinate subgroup through the modular cast to N/d. Conversely, equality of remainders reconstructs an integer multiple of the appropriate shear displacement.

**Theorem 1.10 (Distinct valid denomination-residue pairs give disjoint actual observation orbit supports).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.distinct_anchor_support_disjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.distinct_anchor_support_disjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Different denominations have different additive shear orders. Within one denomination, distinct valid representatives have distinct residues. A shared orbit point would identify the two anchors, contradicting these facts.

**Theorem 1.11 (Every finite list of positive denominations admits a common modulus with enough distinct residue copies).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.exists_denominator_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.exists_denominator_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A product of the positive denominations multiplied by a cardinality factor gives a common nontrivial modulus and enough residue representatives for every list element.

**Theorem 1.12 (A finite denomination list admits disjoint actual orbit supports with total cardinal N times the denomination sum).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.denomination_family_union_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.denomination_family_union_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the finite index equivalence to assign distinct residue representatives even for repeated denominations. Disjointness and the exact single-orbit cardinal theorem compute the union.

**Theorem 1.13 (The actual four-face signed reference transfers row mass N along the horizontal rotor for any integer column table).**

Lean statement: `D5/S3/Combinatorics/Probability/ShearObserverGroup.rotor_signed_reference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ShearObserverGroup.rotor_signed_reference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cyclic subgroup orbit law has total N and preserves both left and right rotor pushes. Subtract it from the identity row and add it to the rotor row while keeping the other three marginals fixed. Negative entries are allowed in this signed reference. The complete denumerant positivity/count bijection is not asserted by this structural module.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.commutator_formula`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.denomination_family_union_card`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.distinct_anchor_support_disjoint`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.exists_denominator_scale`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_intersection_card`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_residue_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.orbitAnchor_support_card`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.rotor_order`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.rotor_signed_reference`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_card`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_orbit_card_gcd`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_shiftOrbit_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ShearObserverGroup.shear_third_commutator_trivial`
- Dependency: [D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets](RepeatedRowDoubleCosets.md)

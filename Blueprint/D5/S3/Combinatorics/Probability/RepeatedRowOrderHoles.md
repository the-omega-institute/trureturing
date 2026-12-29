# Exact arbitrary-mass repeated-row observation holes and translation-orbit support

## Abstract

RepeatedRowOrderHoles

**Theorem 1.1 (The concentrated row table has its actual forward product pushforward).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.rowTable_forward`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.rowTable_forward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composition of the literal pair-table row embedding with group product is left multiplication by the row label.

**Theorem 1.2 (The reverse word invariance uses right multiplication by the conjugated group element).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.reverse_row_invariance`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.reverse_row_invariance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Changing row x to xh changes the reverse word yx to yxh. The required second-input right shift is y maps to yxhx inverse, not the un-conjugated right shift.

**Theorem 1.3 (The actual four-face repeated-row target has a signed integer lift iff its twisted group moment vanishes).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_signed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_signed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the concentrated signed reference table. The same two word observations cancel; the remaining twisted moment equals the rectangle correction, which vanishes precisely for twistedU h zero. No positivity assumption enters this signed criterion.

**Theorem 1.4 (Every nonnegative integer law with the changed input marginals is one literal cell transfer).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_integer_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_integer_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative zero rows vanish, the second row has integer mass one, and the column totals then determine the entire first row.

**Theorem 1.5 (The original forward word rules out every nonnegative integer law).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_no_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_no_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determined singleton transfer shifts one product atom to a different group label. Nonidentity h and group cancellation make the two labels distinct.

**Theorem 1.6 (If the second marginal itself is invariant under both shifts, the explicit rational mixture is real feasible).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_real_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_real_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Mix the two concentrated row laws with weights one over the integer mass and its complement. Both word observations agree at the endpoints.

**Theorem 1.7 (Exact real feasibility is equivalent to a capacity-bounded unit mass invariant submeasure).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.real_feasible_iff_shift_allocation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.real_feasible_iff_shift_allocation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Necessity takes the actual mass on the singleton row and evaluates both literal word equalities under group cancellation; sufficiency constructs the two real rows using that submeasure and its complement in the second marginal.

**Theorem 1.8 (Left and right translations commute on the group).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.translations_commute`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.translations_commute` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The orbit is the equivalence closure of these two reversible shifts and represents their full connected component.

**Theorem 1.9 (Every invariant submeasure is constant on the full translation orbit).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.shift_orbit_constant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.shift_orbit_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induction on the equivalence closure preserves equality through each elementary shift, inversion and composition.

**Theorem 1.10 (Uniform mass one on a complete supported orbit respects all integer capacities).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.orbitAllocation_capacity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.orbitAllocation_capacity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive integer entries on each orbit site are at least one, so the reciprocal of the nonzero orbit cardinality never exceeds them. Outside the orbit the allocation is zero.

**Theorem 1.11 (A unit invariant allocation exists exactly when the support contains an entire orbit).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.shift_allocation_iff_full_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.shift_allocation_iff_full_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Necessity picks a positive site and propagates its equal mass across the orbit. Sufficiency uses the normalized uniform orbit law and integer capacities.

**Theorem 1.12 (Complete arbitrary-integer second-marginal relative-hole classification for the repeated-row baseline target).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_arbitrary_integer_hole_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_arbitrary_integer_hole_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact real support-orbit criterion, actual twisted signed-lift condition and unconditional integer-positive exclusion together classify this target at any mass. Real feasibility also forces nonnegativity of all second-marginal entries.

**Theorem 1.13 (Every real-feasible repeated-row target has degree at least the group order of the transfer element).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_degree_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_degree_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full orbit contains all distinct left powers through one cycle of the element, and each supported site has integer capacity at least one.

**Theorem 1.14 (A commuting-return cyclic orbit yields a target of exact degree orderOf h and is a true hole iff the twisted moment vanishes).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.cyclic_orbit_hole_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.cyclic_orbit_hole_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cyclic orbit is the pushforward of uniform counting mass on the actual cyclic subgroup. Left and conjugated-right shifts reindex this subgroup, and its cardinality is orderOf h.

**Theorem 1.15 (For every eligible nonidentity transfer element, the lower degree bound is sharp).**

Lean statement: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_minimum_attained`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_minimum_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity-anchor orbit gives an exact real nonnegative law and signed integer lift but no nonnegative integer lift. This does not classify unrelated higher-degree target patterns.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.cyclic_orbit_hole_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.orbitAllocation_capacity`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.real_feasible_iff_shift_allocation`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_arbitrary_integer_hole_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_degree_lower`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_integer_transfer`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_minimum_attained`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_no_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_real_feasible`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.repeated_signed_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.reverse_row_invariance`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.rowTable_forward`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.shift_allocation_iff_full_orbit`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.shift_orbit_constant`
- Truth anchor: `D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles.translations_commute`
- Dependency: [D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles](DegreeTwoOrderHoles.md)

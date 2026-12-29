# Actual finite-group denumerant completion and exact multiplier universality

## Abstract

ObserverDenumerantCompletion

**Theorem 1.1 (A disjoint actual orbit family has independent integral potential coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_at`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_at` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The family potential is a sum over orbit membership. At a selected orbit exactly one summand survives by disjointness, so its coordinate is recovered literally.

**Theorem 1.2 (The actual potential mass is the orbit-cardinality-weighted sum of its family coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Interchange the finite site and index sums. Each selected orbit contributes its literal cardinality times its coordinate.

**Theorem 1.3 (Every bounded two-shift invariant integral potential on the family is exactly reconstructed from its anchor values).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual equivalence-generated shift orbit forces a constant potential. Outside all selected orbits, the zero capacity forces that potential to vanish.

**Definition 1.4 (The nonnegative integer denomination fibre is equivalent to the natural-number denomination fibre).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.denumerantNatEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.denumerantNatEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Casting preserves the exact weighted sum; the inverse is the natural value of every nonnegative integer coordinate.

**Theorem 1.5 (Every actual positive two-row baseline table is uniquely its bounded rotor-row potential).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.positive_baseline_decompose`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.positive_baseline_decompose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the actual weighted decomposition to its cast table; the two observed output words give the exact integral potential equations. Reading the rotor row and casting back recovers the entire original integer table.

**Definition 1.6 (The actual positive table fibre is explicitly bijective to the integer denomination equation).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.intDenumerantEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.intDenumerantEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A coordinate tuple assigns a constant transfer to every selected orbit. Its weighted mass is exact and its upper bound follows from the positive denomination sum. The inverse reads the rotor allocation at the orbit anchors; the two inverse equalities reconstruct the actual full table.

**Definition 1.7 (The actual nonnegative integer completion fibre is equivalent to the natural denomination solutions).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.natDenumerantEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.natDenumerantEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compose the explicit integer-table equivalence with the exact nonnegative-integer to natural-coordinate equivalence.

**Theorem 1.8 (The exact cardinality of actual positive completions equals the denomination-solution cardinality).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.actual_completion_card_denumerant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.actual_completion_card_denumerant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the explicit equivalence, rather than counting only possible row orbits. The denomination tuples are finite because all positive weights bound every coordinate.

**Theorem 1.9 (Every nonempty positive denomination family has a real nonnegative baseline table).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.actual_base_real`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.actual_base_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distribute the rotor transfer uniformly as the column indicator divided by the sum of denominations, which is positive. Both shift equations hold and the exact mass is the rotor order.

**Theorem 1.10 (The target at every integer multiplier is the literal dilation of one common four-table target).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.family_four_scale`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.family_four_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each orbit column and its total are linear under dilation; the weighted input scales by the same integer. Thus all four marginal targets scale together.

**Definition 1.11 (The family completion fibre is exactly the literal actual observation fibre of the scaled base target).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.familyDilationEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.familyDilationEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual face-read equivalence identifies the four marginal conditions with observeFourHom. The equality of the scaled targets gives inverse identity-on-tables maps.

**Theorem 1.12 (A positive denomination sum represents one exactly when a denomination equals one).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.denumerant_one_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.denumerant_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any representation of one has a nonzero coordinate, and its positive denomination is at most one. Conversely place one in a coordinate with denomination one.

**Theorem 1.13 (Every nonempty finite positive denomination list is realized by an actual finite shear-group signed and real-feasible target, with exact integer completion fibres at all dilations).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.universal_shear_denumerant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.universal_shear_denumerant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common modulus provides the required disjoint cyclic double cosets. The actual signed reference and real nonnegative baseline certify the base target. Every literal positive dilation fibre is equivalent to the natural denomination equation, and its exact cardinality therefore equals the denumerant. The base has a positive integer lift exactly when a denomination equals one. The native statement does not assert generating-function pole or minimal Ehrhart quasiperiod formulas.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.actual_base_real`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.actual_completion_card_denumerant`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.denumerantNatEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.denumerant_one_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.familyDilationEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.family_four_scale`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.intDenumerantEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.natDenumerantEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_at`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_mass`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.orbitFamily_reconstruct`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.positive_baseline_decompose`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion.universal_shear_denumerant`
- Dependency: [D5/S3/Combinatorics/Probability/ShearObserverGroup](ShearObserverGroup.md)
- Dependency: [D5/S3/Combinatorics/Probability/WeightedRowOrderCompletion](WeightedRowOrderCompletion.md)

# Actual bounded observer fibre realization and complement

## Abstract

ObserverCappedCompletion

**Theorem 1.1 (Independent per-orbit capacities imply exact sitewise bounds).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A selected orbit contributes its unique coordinate by disjointness and outside all selected orbits the potential vanishes.

**Theorem 1.2 (Every bounded invariant potential is reconstructed from its actual anchor sites).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shift invariance determines the potential everywhere on each orbit; zero capacity outside the selected support forces zero there.

**Definition 1.3 (The bounded weighted integer fibre).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.CappedDenumerant`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.CappedDenumerant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A tuple has independent integral capacity constraints and one exact weighted transfer mass.

**Definition 1.4 (The literal actual observer fibre at independent capacities and transfer).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.CappedCompletion`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.CappedCompletion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The row and three word reads use actual four-table functions; each row law is nonnegative.

**Definition 1.5 (The exact actual positive table fibre is equivalent to bounded weighted integer tuples).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedDenumerantEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedDenumerantEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the actual positive baseline decomposition, invariant potential reconstruction and the weighted mass identity; the inverse reads the rotor row at anchors.

**Definition 1.6 (Bounded denomination fibre complement).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedDenumerantComplement`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedDenumerantComplement` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract every coordinate from its own capacity. The total transfer becomes the total capacity mass minus the original.

**Theorem 1.7 (All integral transfer masses in rotor-order units have signed lifts).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.capped_shear_signed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.capped_shear_signed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual twisted signed criterion vanishes because the rotor order annihilates its class. No positivity follows from signed feasibility.

**Theorem 1.8 (A nonnegative invariant baseline admits precisely the continuous interval of transfer masses).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.capped_real_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.capped_real_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the total column mass is positive then take the transfer as a constant fraction of the column. Zero total mass is handled separately.

**Theorem 1.9 (A single finite shear group represents any positive denomination multiset with arbitrary independent capacities and transfer).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.universal_shear_capped`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.universal_shear_capped` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose one common modulus and pairwise disjoint double cosets simultaneously; all future capacity and mass choices inherit the same exact equivalence.

**Theorem 1.10 (Exact total orbit potential mass).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum over actual sites is the prescribed cardinality-weighted sum of the coordinates.

**Theorem 1.11 (The actual bounded observer continuous transfer interval is exact).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.actual_capped_real_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.actual_capped_real_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The prescribed orbit sizes determine the total mass and the rotor scale cancels by positivity.

**Definition 1.12 (Literal table fibres have an exact complement equivalence).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.actual_capped_complement`

*Formalization.* `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.actual_capped_complement` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Transport the denomination-coordinate complement through the actual table equivalence.

**Theorem 1.13 (Universal simultaneous signed, real interval, and bounded positive fibre realization).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.universal_shear_capped_full`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.universal_shear_capped_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same finite group and anchor family work for every independent integer capacity vector and transfer mass; signed feasibility and real feasibility are distinct from exact bounded integer feasibility.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.CappedCompletion`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.CappedDenumerant`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.actual_capped_complement`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.actual_capped_real_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedDenumerantComplement`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedDenumerantEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_mass`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.cappedOrbit_reconstruct`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.capped_real_interval`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.capped_shear_signed`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.universal_shear_capped`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverCappedCompletion.universal_shear_capped_full`
- Dependency: [D5/S3/Combinatorics/Probability/ObserverDenumerantCompletion](ObserverDenumerantCompletion.md)

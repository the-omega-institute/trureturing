# Complete ambient and relative degree-two positive observation classification

## Abstract

GlobalDegreeTwoHoles

**Theorem 1.1 (A real nonnegative observation law forces every integer target entry to be nonnegative).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.real_reads_nonnegative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.real_reads_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All four actual word pushforwards are sums of nonnegative cell masses, and integer casting preserves their order.

**Theorem 1.2 (Every nonnegative integer marginal of mass two is a pair of unit deltas).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.mass_two_atoms`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.mass_two_atoms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract one unit from a positive entry, retain a nonnegative mass-one integer table, and subtract its unique unit atom. Repeated atoms are allowed.

**Theorem 1.3 (Concentration of the first input forces a positive integer law whenever the target is real feasible).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.concentrated_left_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.concentrated_left_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every other row vanishes by nonnegativity. Each remaining cell equals the corresponding integer second marginal, so cast the determined integer table into the given real law.

**Theorem 1.4 (Concentration of the second input forces a positive integer law whenever the target is real feasible).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.concentrated_right_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.concentrated_right_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The symmetric column argument determines the table from the integer first marginal, for arbitrary mass and both word targets.

**Theorem 1.5 (No integer real-feasible degree-zero or degree-one target is a hole).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.degree_le_one_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.degree_le_one_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At mass zero the nonnegative first marginal is zero, and at mass one it is a single delta. The concentration theorem applies to both cases.

**Theorem 1.6 (For two distinct unit pairs the complete ambient failure is a commuting involution midpoint).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_two_unit_ambient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_two_unit_ambient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This excludes integral endpoints and uses the strict interior both-word classification; no signed-lattice condition is assumed.

**Theorem 1.7 (Every ambient degree-two integer cone point lacking a positive integer lift is exactly an involution rectangle).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_global_degree_two_ambient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_global_degree_two_ambient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Real feasibility supplies common totals and nonnegative integer inputs. Decomposition into two atoms followed by concentration exclusion reduces to the distinct unit-pair classification.

**Theorem 1.8 (Complete actual degree-two relative-lattice hole iff for arbitrary integer target tables).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_global_degree_two_hole`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_global_degree_two_hole` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ambient classification gives the exact rectangle and both word deltas, and the genuine signed four-face theorem adds precisely the vanishing of its twisted moment.

**Theorem 1.9 (A true degree-two hole exists exactly when a nonidentity involution has zero twisted moment).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exists_degree_two_hole_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exists_degree_two_hole_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The global classification gives necessity. The identity-anchored rectangle provides sufficiency and lower degree holes are excluded separately.

**Theorem 1.10 (An ambient degree-two failure exists exactly when the group has a nonidentity involution).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exists_degree_two_ambient_failure_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exists_degree_two_ambient_failure_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unlike a true relative-lattice hole, the ambient condition has no twisted eligibility test.

**Theorem 1.11 (Absence of eligible involutions gives positive integer completion for every real and signed feasible target of degree at most two).**

Lean statement: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.degree_le_two_positive_of_no_eligible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.degree_le_two_positive_of_no_eligible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Mass zero and one are handled by concentration; mass two by the complete relative-lattice classification. No higher-degree normality is asserted.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.concentrated_left_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.concentrated_right_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.degree_le_one_positive`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.degree_le_two_positive_of_no_eligible`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_global_degree_two_ambient`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_global_degree_two_hole`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exact_two_unit_ambient`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exists_degree_two_ambient_failure_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.exists_degree_two_hole_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.mass_two_atoms`
- Truth anchor: `D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles.real_reads_nonnegative`
- Dependency: [D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles](DegreeTwoOrderHoles.md)

# Least Horn completion of fixed-action receipt relations

## Abstract

FixedActionRelationClosure

**Theorem 1.1 (Every derived fact holds in every closed assignment).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.reach_least`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.reach_least` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Induction over the Horn derivation proves soundness; the derivable assignment is itself closed.

**Theorem 1.2 (A model exists exactly when contradiction is not derivable).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_iff_no_bad`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_iff_no_bad` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The derivable assignment supplies the least model when the contradiction flag is absent.

**Theorem 1.3 (For a satisfiable system, the least model identifies every individually forced true fact).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.forced_true_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.forced_true_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every model contains every derivation, and the least model is itself admissible.

**Theorem 1.4 (A fact is forced false exactly when making it an additional positive seed yields contradiction).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.forced_false_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.forced_false_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is a single-entry feasibility test, not independent simultaneous freedom of all unforced entries.

**Theorem 1.5 (Closed consistent assignments are closed under pointwise intersection).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_intersection`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_intersection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Horn implications are preserved by intersection, including opposite-order and prescribed negative constraints.

**Theorem 1.6 (Any consistent Horn assignment supplies literal deterministic rectangular-support predicates).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_realizes`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_realizes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both hits force acceptance; acceptance forces every local receipt in its two supports to be accepted.

**Theorem 1.7 (Exact prescribed local acceptances and cross answers are realizable iff no Horn contradiction follows).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.public_completion_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.public_completion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only actual receipt predicates and cross answers are externally prescribed, not auxiliary hit flags. Nonempty rectangle sides give the reverse direction.

**Theorem 1.8 (Literal half-duplex receipt pairs have the Cartesian product of possible local supports).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.independent_receipts`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.independent_receipts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two independent noise coordinates can be combined into a single joint noise assignment.

**Theorem 1.9 (Actual arbitrary Boolean receipt predicates and exchanged pass bits have a solution iff the Horn contradiction is absent).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.boolean_completion_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.boolean_completion_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The raw receipt convention ignores sending coordinates with a fixed dummy; both parties' actual output is the AND under the existing exchange operation. This is a semantics theorem, not native complexity or finite capacity.

**Theorem 1.10 (The literal three-label two-round regression derives contradiction).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_bad`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_bad` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Diagonal seeds force both hits on Z to Y. This forces a previously unaccepted receipt on Y, so X to Y and Y to X both accept.

**Theorem 1.11 (The three-label table admits no actual Boolean protocol).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_no_boolean`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_no_boolean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The contradiction certificate excludes every choice of arbitrary local receipt functions.

**Theorem 1.12 (Every restriction of this same table to two distinct labels admits actual Boolean predicates).**

Lean statement: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_pairs_boolean`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_pairs_boolean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Explicit predicates accept all Alice receipts; Bob uses the isolated relevant bit or ignores it as appropriate, with literal exchange correctness.

## References

- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.boolean_completion_iff`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.forced_false_iff`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.forced_true_iff`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.independent_receipts`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_iff_no_bad`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_intersection`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.model_realizes`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.public_completion_iff`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.reach_least`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_bad`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_no_boolean`
- Truth anchor: `D5/S0/Computability/FixedAction/FixedActionRelationClosure.regression_pairs_boolean`
- Dependency: [D5/S0/Computability/ExactCheckProtocol](../ExactCheckProtocol.md)

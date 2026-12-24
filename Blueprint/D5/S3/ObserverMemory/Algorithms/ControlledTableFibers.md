# Fibers of Labeled Controlled Transition Tables

## Abstract

Classify the labeled transition tables compatible with a complete family of bounded controlled observations.

The state, action and readout types are arbitrary. A table chooses a successor for each action and each labeled state. The readout is common to the original table T and each candidate V. The observations assign an output to every word of length at most the horizon from each individual starting state, including every prefix.

**Definition 1.1 (Compatible tables).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.Compatible`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.Compatible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every labeled start and every word of length at most the horizon, running the word under the candidate and original tables yields the same final readout.

**Theorem 1.2 (Exact signature criterion).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.compatible_iff_signature`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.compatible_iff_signature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The candidate agrees through horizon d+1 if and only if for every action and starting state, the candidate successor and true successor have the same depth-d controlled signature computed under the true table.

From agreement, use a word beginning with the given action and compare its tail with the same tail run from the labeled candidate successor. This makes both tails comparable under the true table. Conversely, induct on the word, first comparing candidate and true tails from the candidate successor, then using the depth-d signature criterion to move to the true successor. The labeled-start quantifier is used in both directions.

**Definition 1.3 (A true signature class).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.ClassFiber`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.ClassFiber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The states projecting to the given class in the existing depth-d signature quotient.

**Definition 1.4 (All compatible update tables).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.Tables`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.Tables` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subtype of deterministic tables agreeing with the true table through horizon d+1.

**Definition 1.5 (Independent successor choices).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.tableEquiv`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.tableEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The compatible tables are equivalent to independent choices from the eligible class for each pair of action and labeled start.

Rewrite compatibility as preservation of the successor's quotient projection, then split the subtype condition over the dependent product.

**Theorem 1.6 (Number of compatible tables).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.card_tables`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.card_tables` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite action and state types, the count is the product over every action and starting state of the size of its true successor's depth-d signature class.

Take the cardinality of the dependent product of successor-class choices.

**Theorem 1.7 (Uniqueness for arbitrary transition tables).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.unique_tables_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.unique_tables_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The table is unique exactly when every class containing a realized true successor is a singleton. An empty action type imposes no condition on the classes.

Every eligible fiber is inhabited by the true successor. The two coordinate evaluations on the dependent product are surjective, so uniqueness of the whole product implies uniqueness in every fiber. Singleton eligible classes force equality entry by entry.

**Definition 1.8 (Deterministic updates from permutations).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.permUpdate`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.permUpdate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the underlying evaluation map of each action's permutation.

**Definition 1.9 (Compatible permutation updates).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.PermTables`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.PermTables` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The compatible transition tables whose action maps are permutations.

**Definition 1.10 (Class-preserving permutations).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.ClassPerm`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.ClassPerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The permutations of states keeping each state's depth-d signature class unchanged.

**Definition 1.11 (Postcomposition by class-preserving permutations).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.postCompositionEquiv`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.postCompositionEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each compatible permutation-valued table is uniquely the true table followed, for each action independently, by a permutation preserving every signature class.

For each action, evaluate the candidate after the inverse true permutation. The signature criterion gives class preservation at every target. The inverse construction postcomposes the true table with these permutations.

**Definition 1.12 (Independent permutations of classes).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.permutationTableEquiv`

*Formalization.* `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.permutationTableEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compatible permutation-valued tables are equivalent to one independent permutation of each true depth-d class for each action.

Apply the existing domain-action stabilizer equivalence to the quotient projection. It restricts each class-preserving permutation to its fibers and joins the fiber permutations into the state permutation.

**Theorem 1.13 (Number of compatible permutation tables).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.card_perm_tables`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.card_perm_tables` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For finite action and state types, multiply the factorials of every true signature class size, then raise that number to the size of the action type.

Take the cardinalities of the dependent product and of the permutation types on each fiber.

**Theorem 1.14 (Uniqueness for permutation tables).**

Lean statement: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.unique_perm_tables_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.unique_perm_tables_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The permutation table is unique exactly when the action type is empty or the true depth-d signature is injective.

When a class has two different states and an action exists, their swap can be postcomposed on just that action, producing a different compatible table. When signatures identify states, equal observed signatures force the same successor at every entry.

## References

- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.ClassFiber`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.ClassPerm`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.Compatible`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.PermTables`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.Tables`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.card_perm_tables`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.card_tables`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.compatible_iff_signature`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.permUpdate`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.permutationTableEquiv`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.postCompositionEquiv`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.tableEquiv`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.unique_perm_tables_iff`
- Truth anchor: `D5/S3/ObserverMemory/Algorithms/ControlledTableFibers.unique_tables_iff`
- Dependency: [D5/S3/ObserverMemory/Algorithms/ControlledFiniteStability](ControlledFiniteStability.md)

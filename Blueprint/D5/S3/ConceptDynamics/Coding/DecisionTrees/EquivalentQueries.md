# Equivalent Boolean Queries in Adaptive Experiments

## Abstract

Adaptive continuation invariance under equivalent Boolean experiments.

**Definition 1.1 (Answer class).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.branch`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.branch` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The candidates giving a specified Boolean answer at a query.

**Definition 1.2 (Strict split).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.Splits`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.Splits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A query strictly splits the current finite candidate set if both answer classes are nonempty.

**Definition 1.3 (Unordered split equality).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.SameSplit`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.SameSplit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two answer classes coincide as finite sets, either with their names preserved or exchanged.

**Definition 1.4 (Eligible queries).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.eligible`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.eligible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Filter the finite legal pool to the queries that strictly split the current candidate set.

**Definition 1.5 (Deterministic selector).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.Selector`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.Selector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The remaining budget, current candidate set and eligible pool determine either a choice from the pool or a stop.

**Definition 1.6 (Terminal candidate sets).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Stop at budget zero or when the selector returns no query. Otherwise reduce the budget by one, erase the chosen query from the legal pool, and concatenate the terminal sets from the two answers.

**Theorem 1.7 (Continuation from equal eligible pools).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves_eq_of_eligible_eq`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves_eq_of_eligible_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a common Boolean readout and selector, legal pools with equal eligible subsets at the current candidate set give identical ordered terminal candidate lists for every continuation budget.

A query that splits a descendant set also splits its ancestor. The two pools therefore agree on eligible queries in each child, and deleting the common next query preserves this equality. Induct on the budget.

**Theorem 1.8 (Swapping equivalent first queries).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves_after_sameSplit`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves_after_sameSplit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If two first queries induce the same unordered split at the current candidates, the two concatenated terminal candidate lists are permutations for every common continuation budget. Each continuation starts from its own answer class and erases its own first query from the same initial pool.

On corresponding children, both first queries are constant. Deleting either gives equal eligible pools. The equal-pool theorem then gives identical lists inside corresponding children. A swap of the first answers only exchanges the two lists. Mapping a leaf cost and applying List.Perm.sum_eq preserves its sum in any additive commutative monoid, including the total weight of mixed terminal sets.

**Definition 1.9 (Least minimizer).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.IsBest`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.IsBest` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An available query is best if its score is minimal and it is least in the fixed linear query order among queries with that score.

**Definition 1.10 (Least representatives).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.representatives`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.representatives` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep the least available query in each class of unordered split equality on the current candidates.

**Theorem 1.11 (Stable selection after removing equivalent choices).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.isBest_iff_representatives`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.isBest_iff_representatives` (`✓ std3`). ∎

*Citation.* Miroslav Klimoš and Antonín Kučera (2015). *Cobra: A Tool for Solving General Deductive Games*. DOI: [10.1007/978-3-662-48899-7_3](https://doi.org/10.1007/978-3-662-48899-7_3). URL: <https://www.fi.muni.cz/usr/kucera/papers/lpar2015.pdf>.

*Commentary.*

If a linearly ordered score is constant on classes of unordered split equality in a finite pool, the least minimizer over the pool is precisely the least minimizer over its least representatives.

The original least minimizer is the least member of its own class, so it is retained. In the converse direction compare any available query with the least member of its class, whose score is equal and whose tie order is no later. The result applies to a lexicographic score of worst child impurity and then worst child size, since both components depend only on the unordered pair of child sets.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.IsBest`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.SameSplit`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.Selector`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.Splits`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.branch`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.eligible`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.isBest_iff_representatives`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves_after_sameSplit`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.leaves_eq_of_eligible_eq`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/EquivalentQueries.representatives`

# Two Queries of Restricted Permutation Families

## Abstract

Sharp two-query composition recovery when the permutations range over finite pools.

**Definition 1.1 (Pool threshold).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.threshold`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.threshold` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a carrier of size n, the threshold is the product of n and the factorial of n minus two.

**Definition 1.2 (Admissible pairs).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.States`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.States` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first table comes from the left pool and the second from the right pool. The two permutations must differ.

**Definition 1.3 (Reachable first-table value).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.Reachable`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.Reachable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A value is reachable if a legal pair has that value at the given position of the first table.

**Theorem 1.4 (Two prescribed entries).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.two_entry_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.two_entry_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two distinct input positions and two distinct prescribed outputs, precisely the factorial of n minus two permutations realize both entries.

Transport a chosen realizing permutation to the identity. The resulting permutations fixing the two inputs correspond to the permutations of their complement.

**Theorem 1.5 (One prescribed entry).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.one_entry_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.one_entry_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a different companion input, precisely the factorial of n minus one permutations realize a prescribed entry.

Partition the single-entry fiber by the image of the companion input and sum the two-entry fiber counts.

**Theorem 1.6 (A determined entry bounds the pool).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.dependent_card`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.dependent_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the value at one input determines the value at a different input throughout a finite pool, the pool size is at most the threshold.

Partition the pool by the first value. In a nonempty part the other value is fixed and different. Composing with the inverse of one representative reduces that fiber to permutations fixing two inputs, equivalent to permutations of their complement. Sum the fiber bounds over the possible first values.

**Theorem 1.7 (A same-answer pair with different second values).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.collision`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Above the threshold, for every ordered pair of different input positions there are two permutations in the pool that agree at the first and differ at the second.

Absence of such a pair would make the second value constant on each fiber of the first.

**Theorem 1.8 (Reachable values are attained values).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.reachable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.reachable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every left-table permutation has an admissible distinct right partner, a first answer is reachable exactly when some left table attains it.

Use the legal pair for the forward implication. Conversely choose an admissible right partner for the given left table.

**Theorem 1.9 (Forced order above the pool threshold).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.exact_order_of_large_pools`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.exact_order_of_large_pools` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the finite carrier has at least three elements. The left pool must have size strictly greater than the threshold, and the right pool strictly greater than the threshold plus one, or the threshold if the pools are disjoint. Exact recovery of the composition from two returned values holds precisely when the first query reads the first table at the target input and the second query reads the second table at the first answer throughout the reachable answers.

The right pool after removing the fixed left table still has a same-answer pair for any two different inputs. The left pool after removing a fixed right table has more members than a single-entry fiber, so its target value varies. These facts exclude reading one table twice. For an incorrect first-table position, choose a collision from the full left pool and a right table distinct from both witnesses. For a right-first query choose an admissible intermediate value distinct from its queried position and use the right-pool collision. The same right-pool argument excludes an incorrect second key on any reachable branch. With the specified keys the second answer equals the target.

**Theorem 1.10 (Sharpness for a common pool).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.sharply_recoverable`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.sharply_recoverable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every carrier of size at least three and every two distinct inputs x and j, there is a common pool of size the threshold plus one. A protocol recovers the composition for all ordered pairs of different permutations from the pool, even though it reads the second table at j when the reachable first answer is x.

Choose a fixed-point-free function omitting x. Take all permutations whose value at x is that function applied to their value at j, then add the identity. Each possible value at j contributes one full two-entry fiber. If the first answer is x, the first permutation is the identity and the second belongs to the constrained family. The function then recovers the desired entry from the answer at j. On the other branches the protocol follows the composition.

**Theorem 1.11 (Sharpness for two disjoint pools).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.sharply_recoverable_disjoint`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.sharply_recoverable_disjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every carrier of size at least three and every two distinct inputs x and j, there are disjoint pools both of size exactly the threshold. A protocol is exact throughout the admissible pairs and reads the right table at j when the reachable first answer is x.

Use the same right-table constraint. On the left take a constraint family for a second fixed-point-free function which differs pointwise from the right-table function and sends j to x. Both pools consist of full two-entry fibers and are disjoint. The left pool contains the identity, so the exceptional branch is reachable, and the same decoding rule works.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.Reachable`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.States`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.collision`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.dependent_card`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.exact_order_of_large_pools`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.one_entry_fiber_card`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.reachable_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.sharply_recoverable`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.sharply_recoverable_disjoint`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.threshold`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder.two_entry_fiber_card`
- Dependency: [D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder](PermutationQueryOrder.md)

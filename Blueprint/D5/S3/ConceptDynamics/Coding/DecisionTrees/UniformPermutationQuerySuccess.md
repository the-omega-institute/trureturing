# Uniform Two-Query Permutation Composition

## Abstract

The finite carrier I has size n ≥ 3. The tables A and B are independent uniform permutations, and x is the target input. Count correct composition predictions from two deterministic entry queries.

**Definition 1.1 (Optimal branch count).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.branchMaximum`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.branchMaximum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a carrier of size n, write m for the factorial of n minus one, l for the factorial of n minus two, and P for the factorial of n. After a prescribed first answer, the branch maximum is m squared for querying one table twice, mP for A(x) followed by B at the first answer, 2m squared for reading B then A at the target input, and Pl for the remaining mixed orders.

**Definition 1.2 (Success count).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.successCount`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.successCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count the ordered permutation pairs on which the chosen decoder of the two answers returns the composition at the target input. The two permutations are independent, and equal permutations are included.

**Theorem 1.3 (Exact optimal count for a fixed adaptive policy).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.exact_success_count`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.exact_success_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any carrier of size at least three and every first key and second-key function of the first answer, every deterministic decoder succeeds on at most the sum of the branch maxima. There is a decoder attaining this sum.

Partition the successful pairs by the first answer. The one- and two-entry permutation fiber counts determine each branch by distinguishing the two table choices and the queried positions. Independently choose an attaining decoder for each first-answer branch.

**Definition 1.4 (Uniform success fraction).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.successFraction`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.successFraction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide the success count by the number of ordered pairs of permutations, the square of the factorial of n.

**Theorem 1.5 (First query at the target input of A).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_target_fraction`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_target_fraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed second-query policy, let c be the number of first answers for which the policy queries B at that answer, u the number for which it queries B at another position, and v the number for which it queries A. The best success fraction is (c + u/(n-1) + v/n)/n.

Sum the three types of branch maxima and divide by the number of ordered pairs. The factorial recurrence gives the three fractions, and the exact count supplies attainment.

**Theorem 1.6 (First query at a different input of A).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_other_fraction`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_other_fraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the first query at an input other than the target input, every adaptive policy and decoder has success fraction at most 1/(n-1). This fraction is attained while querying B at an input different from the first answer on every branch.

The mixed-order branch maximum is at least the same-table branch maximum. Sum that bound over all first answers and use an attaining mixed-order policy.

**Theorem 1.7 (First query in B).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_second_table_fraction`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_second_table_fraction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the first query anywhere in B, every adaptive policy and decoder has success fraction at most 2/n. Reading A at the target input on the second query attains the bound.

Reading A at the target input splits each branch into the case where its answer is the queried B input and all other values. Both parts contribute the same count. The remaining query types have no greater branch maximum.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.branchMaximum`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.exact_success_count`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_other_fraction`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_second_table_fraction`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.first_target_fraction`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.successCount`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess.successFraction`
- Dependency: [D5/S3/ConceptDynamics/Coding/DecisionTrees/RestrictedPermutationQueryOrder](RestrictedPermutationQueryOrder.md)

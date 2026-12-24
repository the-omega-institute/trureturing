# Permutation Query Budgets Under a Demonstrated Order

## Abstract

Exact query budgets for evaluating the composition order selected by a demonstration.

Let A and B be unknown permutations of a finite type I of size n. Put P = B after A and Q = A after B. A public demonstration gives input d and answer e, and a public query gives input x. Each read selects one of the two tables and returns the value at one address.

**Definition 1.1 (Admissible pairs).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.Admissible`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.Admissible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four endpoints P(d), P(x), Q(d), and Q(x) are pairwise distinct, and e is either P(d) or Q(d).

**Definition 1.2 (Selected query endpoint).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.selected`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.selected` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Return P(x) if e = P(d), and return Q(x) otherwise. On an admissible pair this uses the unique order that realizes the demonstration.

**Definition 1.3 (Legal input type).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.World`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.World` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subtype of permutation pairs satisfying the promise at the given public demonstration and query.

**Definition 1.4 (Deterministic adaptive protocol).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.Protocol`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.Protocol` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A passive protocol on the existing permutation query keys. At each node its choice of the next subtree depends on the returned table entry.

**Definition 1.5 (Adaptive transcript).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.observe`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.observe` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Execute the protocol on a legal pair and record the keys and their returned values in order.

**Definition 1.6 (Fixed-address readout).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixedRead`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixedRead` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read both tables at the prescribed finite set of keys. The readout is indexed by these keys. A fixed list of addresses returns a tuple obtained from this readout by ordering its entries and repeating entries when required.

**Theorem 1.7 (Four reads for arbitrary public parameters).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.adaptive_upper`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.adaptive_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any d, e, and x in a type with decidable equality, there is a correct deterministic adaptive protocol taking exactly four reads on every admissible input.

Read A(d) and then B(A(d)). Compare the second answer with e, and choose the corresponding composition order for two reads at x. The last returned entry is the selected target.

**Theorem 1.8 (Exact adaptive budget).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.adaptive_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.adaptive_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If n is at least six, a deterministic adaptive protocol and decoder correct on all legal inputs exist with at most budget reads on every legal input if and only if d = x or budget is at least four. The demonstration answer e is arbitrary.

Two reads compute P(d). Its comparison with e selects the order for two reads at x. When d = x the legal input type is empty. For d different from x, choose a base pair of permutations constructed from transpositions on six distinct labels, using different patterns according to whether e coincides with either input. Four legal modifications change the target, each changing answers on a separate block of keys. If the execution on the base pair avoids a block, the corresponding modification yields the same full transcript by induction along that execution. This contradicts recovery, so at least four reads occur on the base pair.

**Theorem 1.9 (Exact criterion for fixed addresses).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixed_recoverable_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixed_recoverable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If n is at least eight, the target on the legal pairs can be recovered from a fixed set of keys if and only if d = x or at most one entry of each table is unread. The public answer e may be arbitrary.

When d = x, the promise would require P(d) to differ from itself, so every decoder is correct on the empty legal input type. A permutation is determined by all but one entry. For d different from x, for any two unread entries of one table, extend partial injections to two permutations. In the selected order the other table routes d to a third address and x to the first unread address. The first table sends the third address to e. Choose the unselected endpoints to avoid e and both candidate query answers. Swapping the two unread entries then preserves the promise and every read while changing the target. Exchanging the two table names gives the same obstruction for the other table.

**Theorem 1.10 (Exact fixed-address budget).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixed_budget_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixed_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If n is at least eight, there is a fixed set of at most budget addresses and a decoder correct on all legal inputs if and only if d = x or budget is at least 2(n-1).

For d = x the empty key set suffices. Otherwise the complement of any correct set injects into the two table labels by the fixed-address criterion, so at most two addresses may be omitted. The same criterion permits omitting any single address in each table, attaining the bound.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.Admissible`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.Protocol`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.World`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.adaptive_budget_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.adaptive_upper`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixedRead`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixed_budget_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.fixed_recoverable_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.observe`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder.selected`
- Dependency: [D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder](PermutationQueryOrder.md)
- Dependency: [D5/S3/ConceptDynamics/Experiment/PassiveAdaptiveTranscriptUpperBound](../../Experiment/PassiveAdaptiveTranscriptUpperBound.md)
- Dependency: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion](../../Restoration/TargetRecoveryCriterion.md)

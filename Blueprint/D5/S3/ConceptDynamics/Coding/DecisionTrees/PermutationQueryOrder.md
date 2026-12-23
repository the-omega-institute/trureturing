# Sharp Order of Two Permutation Queries

## Abstract

Exact two-query recovery of a composition of independent permutations.

Let I be any type, with no finiteness assumption. The input is an ordered pair of independently varying permutations A and B of I. Fix an element x of I. Every key selects one of the two permutations and one input element. A deterministic protocol fixes the first key and selects the second key from the first returned value.

**Definition 1.1 (Input).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.Input`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.Input` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The ordered pair of permutations of I.

**Definition 1.2 (Query key).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.Key`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.Key` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A Boolean table selector and an element of I. False selects the first permutation and true the second.

**Definition 1.3 (Single entry answer).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.answer`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.answer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the permutation selected by the Boolean component to the input in the other component.

**Definition 1.4 (Two-answer transcript).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.transcript`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.transcript` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Return the answer to the fixed first key and the answer to the next key selected by that first value.

**Definition 1.5 (Composition target).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.target`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.target` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the first permutation at x and then apply the second permutation to the result.

**Theorem 1.6 (Exact query order on at least three elements).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.exact_order_of_three`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.exact_order_of_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that for each pair u and v of elements there exists an element distinct from both. For every x, first key k and second-key function next, the composition target factors through the two-answer transcript if and only if k selects the first permutation at x and next(t) selects the second permutation at t for every possible first answer t.

Universal correctness first forces each execution to query both tables. Otherwise a transposition on the unqueried table changes the target without changing either answer. With just one queried slot in each table, a point distinct from the missing target slot and the queried slot allows the same transposition argument. Thus both keys along the composition must be visited. The first key cannot already name an arbitrary first-permutation output, because independently varying that permutation can move x to a different output. The first key must be the first permutation at x. All first answers are realized by some permutation, so the second key is forced on the entire answer type. Conversely, under the stated order the second returned value is the target.

**Theorem 1.7 (Sharpness on two elements).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.two_element_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.two_element_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be equivalent to the Boolean type. For any x and b, the protocol that first queries the second permutation at b and then queries the first permutation at x admits a deterministic decoder of the composition target.

The first answer is B(b) and the second is A(x). If A(x)=b the decoder uses B(b). Otherwise injectivity of B forces its value at A(x) to be the other of the two elements. This is a reversed-order protocol with exact recovery on the whole input space.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.Input`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.Key`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.answer`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.exact_order_of_three`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.target`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.transcript`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/PermutationQueryOrder.two_element_reverse`
- Dependency: [D5/S3/ConceptDynamics/Restoration/TargetRecoveryCriterion](../../Restoration/TargetRecoveryCriterion.md)

# Four Observations of Two Permutations

## Abstract

Compatibility and finite image cardinality for four observations of two permutations subject to a demonstrated composition.

**Definition 1.1 (Four observations).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.readings`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.readings` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At the query input, record each permutation's value followed by both orders of composition.

**Definition 1.2 (Compatibility).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.Compatible`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.Compatible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two compositions give distinct values. In each table, the two prescribed rows name equal inputs exactly when they prescribe equal outputs.

**Theorem 1.3 (Prescribed demonstration answer).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.fixed_readings_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.fixed_readings_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The carrier has at least five labels. The demonstration and query inputs differ, and the four composition endpoints must be pairwise distinct. The prescribed answer must occur at one of the demonstration endpoints. Realizability holds exactly when the four query observations are compatible, the prescribed answer differs from both query endpoints, and the following obstruction is absent. The answer, demonstration input and two first values coincide, while both query endpoints differ from the query input.

Construct two partial tables by choosing the intermediate and final values at the demonstration input. Keep equality of row addresses equivalent to equality of assigned values in each table. Pinned Mathlib's extension theorem turns each finite compatible table into a permutation.

The distinct-input hypothesis prevents repeated endpoints. On a four-label carrier with distinct labels x,d,u,v, prescribe both first values to be d and the two query endpoints to be u,v. At d, each composition would have to avoid u,v by admissibility and avoid d by injectivity. Both would then have to equal x.

**Theorem 1.4 (Variable demonstration answer).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.variable_answer_readings_iff`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.variable_answer_readings_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same size and distinct-input hypotheses, allowing the answer to vary leaves exactly the compatibility conditions. One may choose an answer outside the two query endpoints and the demonstration input.

**Definition 1.5 (Finite observation image).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.image`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.image` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Collect distinct quadruples over the pairs of permutations admissible for at least one demonstration answer.

**Theorem 1.6 (Cardinality of the observation image).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.card_image`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.card_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct demonstration and query inputs on a carrier of size n at least five, the image has (n − 1)(n − 2)(n² − 2n + 4) elements.

Count compatible endpoint pairs for each pair of first observations. When both first observations equal the query input there are no choices. When exactly one equals it, one composition endpoint is forced and the other excludes two labels. When neither equals it, exclude one label in each endpoint coordinate and remove pairs with equal endpoints before summing.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.Compatible`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.card_image`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.fixed_readings_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.image`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.readings`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.variable_answer_readings_iff`
- Dependency: [D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder](DemonstratedPermutationOrder.md)

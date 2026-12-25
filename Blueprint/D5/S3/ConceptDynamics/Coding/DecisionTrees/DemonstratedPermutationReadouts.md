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

Write a=A(x), b=B(x), u=B(a), and v=A(b). At the demonstration input write m=A(d), n=B(d), p=B(m), and q=A(n). In each partial table, row addresses must agree exactly when their assigned values agree. These tests determine which choices are available for m,n,p,q.

When d=b and d differs from a, the first table forces m=v. If v=x, then p=b, and if v=b, then p=n. The available endpoint and intermediate labels supply the remaining choices, with the answer prescribed at whichever endpoint can take it. When d=a and d differs from b, exchange the two tables. When d=a=b, both intermediate values are forced. If v=x then p=d, and if u=x then q=d. If neither equality holds, injectivity excludes d at both endpoints. Every other permitted answer can be assigned to one endpoint, leaving at most four excluded labels for the other.

When d differs from both a and b, orient the two orders so e can serve as the first endpoint. This rules out a forced-address conflict when e=b and v=x, and the simultaneous exclusion of both x and d by u and e. Choose m outside the already used first-table images and d, with m=x exactly when e=b. Seek a new n outside the known row and endpoint exclusions, and a new q outside the occupied images and other endpoints. If the set excluded for q exhausts five labels, reuse the x or d row of A when its image meets the endpoint constraints. If the set excluded for n exhausts the carrier, the visible labels exhaust it as well. The assignments then split according to a=b, or to v=b when a differs from b. In the latter case the available labels force a=u or a=e. The case a=e uses a further order swap. These cases give compatible partial tables. Pinned Mathlib's extension theorem completes each table to a permutation.

Coincident inputs force repetition within both orders. Admissibility requires all four endpoints to be pairwise distinct. On a four-label carrier with distinct labels x,d,u,v, prescribe both first values to be d and the two query endpoints to be u,v. At d, each composition would have to avoid u,v by admissibility and avoid d by injectivity. Both would then have to equal x.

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

Count compatible endpoint pairs for each ordered pair of first observations. When both equal the query input there are no endpoint choices. There are 2(n − 1) first pairs with exactly one entry equal to the query input. Each forces one endpoint and admits n − 2 choices for the other.

For first pairs with neither entry equal to the query input, the endpoint rectangle has (n − 1)² elements. Equal first entries give n − 1 such first pairs, each with n − 1 diagonal endpoints to remove. Distinct first entries give (n − 1)(n − 2) first pairs, each with n − 2 diagonal endpoints to remove. Summing the three contributions gives the displayed cardinality.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.Compatible`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.card_image`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.fixed_readings_iff`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.image`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.readings`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationReadouts.variable_answer_readings_iff`
- Dependency: [D5/S3/ConceptDynamics/Coding/DecisionTrees/DemonstratedPermutationOrder](DemonstratedPermutationOrder.md)

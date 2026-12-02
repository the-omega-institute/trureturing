# Scores on the complete product of two Bob graphs

## Abstract

Exact endpoint scores and physical payoffs on a complete product Bob graph.

**Definition 1.1 (Additive weights on pairs of states).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.productMatrix`

*Formalization.* `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.productMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For state types I and U, real matrices A and K, and a real scale ε, the product matrix entry from (i, u) to (j, v) is A(i, j) + ε K(u, v).

**Theorem 1.2 (Separable scores along an arbitrary word).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.endpointScores_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.endpointScores_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I and U be finite nonempty state types. For any real matrix families M and K on a common letter type, any finite word a, and ε ≥ 0, initialize the product scores at x(i) + ε y(u) for arbitrary real functions x and y. The final score at (j, v) is the final score at j from x using M plus ε times the final score at v from y using K. The formula includes the empty word and ε = 0. At each update the minimizing predecessor in each factor can be chosen independently.

**Theorem 1.3 (The offline minimum splits into the two factor minima).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.matrixMinimum_product`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.matrixMinimum_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the same finite nonempty state types, matrix families, word a, and ε ≥ 0, the product payoff with both Bob endpoints free is the free-endpoint payoff for M plus ε times the free-endpoint payoff for K. Each payoff is the minimum sum of edge weights along a Bob walk of the word's length.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.endpointScores_product`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.matrixMinimum_product`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61ClockedProduct.productMatrix`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/MeyerovitchYoungQ61AssignmentGuards](../MeyerovitchYoungQ61AssignmentGuards.md)

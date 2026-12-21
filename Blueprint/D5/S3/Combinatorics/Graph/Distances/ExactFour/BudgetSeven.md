# Exact four-adjacency excess

## Abstract

Exact four-adjacency excess for joins with one universal vertex.

**Theorem 1.1 (The largest feasible excess at budget seven is three).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven.excessValues_isGreatest_seven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven.excessValues_isGreatest_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

A seven-element generator limits the graph to at most ten vertices. At order ten, the checked join masks guarantee that some vertex can be deleted from the full generator. Smaller bases satisfy the bounds for sizes five and six. An order-nine graph attains excess three.

**Theorem 1.2 (The exact supremum at every budget).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven.E4_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven.E4_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For finite nonempty simple graphs whose join admits a four-adjacency generator, the feasible set is nonempty exactly from budget five. The supremum is zero for the empty feasible set below five. It is one, two and three at budgets five, six and seven, respectively. From budget eight it is one plus the integer quotient of the budget by two.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven.E4_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven.excessValues_isGreatest_seven`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension](../JoinAdjacencyDimension.md)

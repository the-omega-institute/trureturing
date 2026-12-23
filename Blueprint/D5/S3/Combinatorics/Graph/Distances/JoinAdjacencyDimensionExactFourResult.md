# Exact four-adjacency excess for single-vertex joins

## Abstract

The exact largest four-adjacency excess under a budget on the base dimension.

Khan, Hayat and Haidar ask in arXiv:2612.29991v1, Remark 7.4, “Determining the exact value of E₄(s) remains open.” Section 7 defines the supremum when eligible graphs exist. It ranges over finite simple graphs of positive order, including disconnected graphs, whose base four-adjacency dimension is at most s and whose join with a single universal vertex has a 4-adjacency generator.

**Definition 1.1 (The value as a function of the budget).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult.E4Value`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult.E4Value` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

For natural s at most seven, E4Value is the truncated natural difference s − 4. For s at least eight it is one plus the floor of s divided by two.

**Theorem 1.2 (The exact excess and its attainment).**

$$\forall s : Nat, \operatorname{E4}\left(s\right) = \operatorname{ofNat}\left(\operatorname{E4Value}\left(s\right)\right) \land (\operatorname{Nonempty}\left(\operatorname{ExcessValues}\left(s\right)\right) \iff 5 \leq s) \land (5 \leq s \implies (\operatorname{IsGreatest}\left(\operatorname{ExcessValues}\left(s\right), \operatorname{ofNat}\left(\operatorname{E4Value}\left(s\right)\right)\right) \land \operatorname{ExactValue}\left(s, \operatorname{E4Value}\left(s\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult.E4_exact` (`✓ std3`). ∎

*Resolves.* `Problems/khan-hayat-haidar-2026-remark-7-4-exact-four-excess` (proved) by `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult.E4_exact`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"khan-hayat-haidar-2026-remark-7-4-exact-four-excess","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult.E4_exact","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Murad ul Islam Khan, Sakander Hayat, and Ghulam Haidar (2026). *The k-metric dimension of joins and lexicographic products of graphs*. DOI: [10.48550/arXiv.2612.29991](https://doi.org/10.48550/arXiv.2612.29991). URL: <https://arxiv.org/abs/2612.29991v1>.

*Commentary.*

Adjacency distance is zero at equality, one across an edge and two otherwise. A 4-adjacency generator distinguishes each distinct pair in at least four selected positions. ExcessValues s is the set of join dimension minus base dimension for the eligible graphs, computed in the extended naturals. Both dimensions are finite and the base dimension is at most the join dimension. E4 is the extended-natural supremum, and ofNat is the natural-number inclusion. ExactValue s d says that an eligible graph has join dimension equal to its base dimension plus d and that every eligible graph has join dimension at most its base dimension plus d.

Below budget five the class is empty. The extended-natural supremum of the empty set is zero, and no graph attains a value there. At budgets five, six and seven the respective maxima are one, two and three. At every budget s at least eight the maximum is one plus the floor of s divided by two.

The small attaining graphs have orders five, seven and nine and dimension pairs (5, 6), (6, 8) and (7, 10). Their open-neighborhood masks, with bit j for old vertex j from zero, are [12, 24, 17, 3, 6], [88, 104, 112, 51, 45, 30, 7] and [304, 208, 480, 384, 387, 133, 262, 318, 221]. The first five, six and seven vertices, respectively, form minimum generators in the base. In each join the whole vertex set is a minimum generator. A full set of exactly four distinguishers for a pair must lie in every generator, and checked tight pairs force these minima.

For the upper bounds, label a minimum generator of size t and encode its symmetry and zero diagonal by upper-triangle bits. Each outside vertex gives a mask of its neighbors on that generator. Basis pairs and mixed pairs must have at least four distinguishers, with each basis endpoint counted in its coordinate. Two outside masks must differ in at least four coordinates. The finite checks exclude size four and bound the number of outside vertices by zero, one and three at sizes five, six and seven. Feasibility makes the full join a generator. Only the order-ten branch with a seven-element basis needs a deletion to obtain the upper bound at budget seven.

For seven-element bases, checked vertex augmentation and permutations cover all 2,097,152 labelled codes using 1,044 representatives. The second full-range certificate covers every admissible triple and all eight assignments of the three outside edges. For a feasible join of an order-ten base encoded in this way, the union of the full distinguisher sets of size four omits a vertex. The graph relabeling identifies the actual join with the checked rows and transports deletion of that vertex back. Every tight pair keeps all four distinguishers and every other pair loses at most one. Both full-range certificates are used in the kernel proof of the unconditional budget-seven result.

For budget s at least eight, the repair bound for base dimension t ≤ s gives excess at most max(4, 1 + floor(t/2)), hence at most 1 + floor(s/2). Take r = floor(s/2) and use H₄,ᵣ from Theorem 7.2. Its vertices are r rows of three columns, with adjacency exactly across different rows and either different columns or two zero columns. Its nonzero columns give a base generator of size 2r. The apex and each zero-column vertex force the apex and that entire row, so the feasible join requires all 3r + 1 vertices. The repair bound forces the base dimension to equal 2r. This attains the stated maximum at both budgets 2r and 2r + 1.

At a graph’s own base dimension t the formula gives excess at most 1 + floor(t/2), so the optimal intercept at slope 3/2 is one, attained by H₄,ᵣ for every r at least four. Through order ten the excess is at most three, first attained by the nine-vertex witness. The leading coefficient of E₄(s) is one half. The separate least-order result for a violation of the additive four bound still gives twelve, with H₄,₄ realizing excess five at order twelve. The earlier five-adjacency slope bound gives an admissible intercept of four. The optimal five-adjacency intercept and exact excess function are beyond this result.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult.E4Value`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionExactFourResult.E4_exact`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/ExactFour/BudgetSeven](ExactFour/BudgetSeven.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimension](JoinAdjacencyDimension.md)

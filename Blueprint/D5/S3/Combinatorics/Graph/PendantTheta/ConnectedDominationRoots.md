# Connected domination roots of pendant theta graphs

## Abstract

Pendant theta root limits have an exact locus and an explicit nonreal arc.

**Definition 1.1 (Evaluation on actual vertex subsets).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.connectedDominationEval`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.connectedDominationEval` (`✓ std3`).

*Citation.* Pingping Shao; Chengye Zhao (2026). *On the Roots of Connected Domination Polynomials*. DOI: [10.48550/arXiv.2609.06569](https://doi.org/10.48550/arXiv.2609.06569). URL: <https://arxiv.org/abs/2609.06569v5>.

*Commentary.*

The graph T_n has two terminals joined by n internally disjoint length-three paths. Each terminal has one private pendant leaf. The evaluation D_c(T_n,z) sums z to the power of the subset cardinality over the full vertex powerset filtered by induced connectivity and domination. Each selected subset must induce a nonempty connected graph, and every vertex outside the subset must have a neighbour in it. Each qualifying subset contributes once.

**Definition 1.2 (Finite root limits).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.IsRootLimit`

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.IsRootLimit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A complex point w is a finite root limit if there are strictly increasing positive natural indices n_k and complex roots z_k converging to w with D_c(T_{n_k},z_k) = 0 for every k.

**Theorem 1.3 (Exact locus and an explicit arc).**

Lean statement: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.result` (`✓ std3`). ∎

*Resolves.* `Problems/shao-zhao-connected-domination-limit-curve` (proved) by `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"shao-zhao-connected-domination-limit-curve","declaration_gid":"D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pingping Shao; Chengye Zhao (2026). *On the Roots of Connected Domination Polynomials*. DOI: [10.48550/arXiv.2609.06569](https://doi.org/10.48550/arXiv.2609.06569). URL: <https://arxiv.org/abs/2609.06569v5>.

*Commentary.*

For every positive integer n and every complex z,$\left(D_{c}\right)\left(T_{n}, z\right)=z^{2}(1+z)^{2}((1+z)^{2n}-(1+2z)^{n})$. The connected domination characterization requires both terminals and at least one pair of internal vertices from the same path. The terminal choices contribute z squared and the two optional leaves contribute (1+z) squared. The difference counts all internal path selections minus those containing no complete internal pair.

The finite root limits are exactly the point -1 and the locus$\lvert1+z\rvert^{2}=\lvert1+2z\rvert$. The evaluation identity transfers each zero between the actual graph sum and the difference-of-powers formula at the same index. Applying the root-limit equivalence for the formula in both directions preserves the indices, the roots and convergence.

On the real interval [0,1/2], the arc is$t \mapsto t-1+i\sqrt{2-t^{2}+\sqrt{5-4t}}$. Its two radicands are positive on the interval, and the real coordinate recovers the parameter. The arc is continuous and injective, every point on it is a finite graph root limit with positive imaginary part and |1+z| > 1, and the interval has an interior point.

For p ≠ 1, Dod's Lemma 6.57 converts the vertex-subset polynomial to connected domination reliability by substituting z = p/(1−p) and multiplying by (1−p) to the power 2n+4. The resulting polynomial is p²[1−(1−p²)ⁿ], with value 1 at p = 1. https://d-nb.info/1220912212/34

Brown and DeGagné's equation (1) gives the factor 1−(1−p²)ⁿ as the two-terminal edge reliability of n internally disjoint length-two paths. Fixing the path length at two in the root-of-unity calculation in their proof of Theorem 3.1 gives the limit curve |1−p²| = 1. At z ≠ −1, the inverse substitution p = z/(1+z) gives 1−p² = (1+2z)/(1+z)² and pulls that curve back to the locus above. The isolated root −1 comes from the factor (1+z)² in the vertex-subset polynomial. https://arxiv.org/abs/2006.09908v1

The pendant theta vertex subsets realize this curve for connected domination and answer the limit-curve clause of Shao and Zhao, Section 5.2, Open Problem 4. Priority for the connected-domination construction remains unverified.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.IsRootLimit`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.connectedDominationEval`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/ConnectedDominationRoots.result`
- Dependency: [D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections](ConnectedSelections.md)
- Dependency: [D5/S3/Combinatorics/Graph/PendantTheta/EquimodularArc](EquimodularArc.md)
- Dependency: [D5/S3/Combinatorics/Graph/PendantTheta/RootLimits](RootLimits.md)
- Dependency: [D5/S3/Combinatorics/Graph/PendantTheta/SelectionWeights](SelectionWeights.md)

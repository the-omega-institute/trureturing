# Reconstruction from Size-Indexed Sum-Compositions

## Abstract

The vertex labels of the spider with arm lengths 1, 4, and 20m+7 are uniquely determined by the separate sum-composition at every order.

Dailly and Lehtilä define the order-t sum-composition S_t in Definition 1 and use these individual queries in the proof of Theorem 21 on S_{1,1,k}. Section 6 asks about S_{1,k,ℓ} with k>1 and large ℓ. Here k=4, and every order from 1 through 20m+13 remains available. The printed S in Definitions 1 and 2 instead adds those vectors into a single vector.

**Definition 1.1 (Connected induced sets at a given order).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.connectedSetsAt`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.connectedSetsAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For a finite vertex type, graph G, and natural n, retain exactly the finite vertex sets of cardinality n whose induced graphs are connected. Each retained vertex set contributes once.

**Definition 1.2 (Each coordinate of the order query).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.sumComposition`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.sumComposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For a labeling f and a symbol a, sum the number of occurrences of a over all connected induced n-vertex sets. Equal compositions from different induced sets supply separate contributions.

**Theorem 1.3 (Every order determines every label).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.dailly_sumComposition_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.dailly_sumComposition_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For every natural m and every symbol type Σ, the map from labelings f to the family of sumComposition(G,f,i.val+1) indexed by i in Fin(|V(G)|) is injective, where G is the spider of lengths 1, 4, and 20m+7. For each symbol, subtract the two vertex indicators as integers. The full query, the size-two degree sum, and the all-but-one leaf-deletion query force the center difference to be zero. All orders then force the weighted incidence polynomial to be zero. The short-arm weight d lies between −1 and 1, so the polynomial kernel forces every remaining difference to vanish. Testing the symbol at each vertex yields pointwise equality of the labelings.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.connectedSetsAt`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.dailly_sumComposition_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition.sumComposition`
- Dependency: [D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel](PolynomialKernel.md)
- Dependency: [D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence](SpiderIncidence.md)

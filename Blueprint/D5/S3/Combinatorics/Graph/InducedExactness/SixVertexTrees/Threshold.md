# Exact thresholds for three six-vertex trees

## Abstract

The broom, double star and three-one-one spider have exact host threshold fifteen.

**Definition 1.1 (An exact host of order sixteen).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The claim asks for a graph on sixteen vertices exact for at least one of the broom, double star and spider with legs of lengths three, one and one.

**Theorem 1.2 (Exclusion at order sixteen).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every component has at most five vertices, two successive pairs can be chosen while leaving at least six vertices separated from both pairs. That residue contains a nonadjacent pair, so the six selected vertices fit within two disjoint edges and two isolates. Otherwise take a component with at least six vertices. Its vertices cannot form a clique and it contains a triple that fits in a three-vertex path. When the exterior meets two or more components, three exterior vertices fit within an edge and an isolate. The connected bound forces this case for the spider. The double star also admits two disjoint three-vertex paths when the exterior is a single component. For the broom, a component on at least seven vertices supplies an independent triple and a fourth vertex. Together with two exterior vertices they fit within a claw and an edge. Each resulting graph is a proper spanning subgraph of the respective tree.

**Theorem 1.3 (Exact value fifteen).**

Lean statement: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.exact_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.exact_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yair Caro, Zsolt Tuza and Christina Zarb (2026). *Induced/Incomparable versus Ramsey*. DOI: [10.48550/arXiv.2605.22077](https://doi.org/10.48550/arXiv.2605.22077). URL: <https://arxiv.org/abs/2605.22077v2>.

*Commentary.*

For each of the broom, double star and spider with legs of lengths three, one and one, an exact host exists on fifteen vertices. Every exact host on Fin n has n at most fifteen. The lower bound is the three-clique construction from Theorem 5.1(2) of Caro, Tuza and Zarb. For the upper bound, a larger finite host has an induced restriction on sixteen vertices, and exactness passes to that restriction. In the component argument, for any positive k, any connected restricted-exact graph of order at least k has a connected induced restriction of order k that still satisfies RestrictedExact. The separate exclusions at orders eleven, eleven and eight therefore bound the corresponding component orders by ten, ten and seven. This determines f(T) for the three specified cases of Question 1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.exact_threshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Threshold.result`
- Dependency: [D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomCertificate](BroomCertificate.md)
- Dependency: [D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/DoubleStarCertificate](DoubleStarCertificate.md)
- Dependency: [D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/SpiderCertificate](SpiderCertificate.md)

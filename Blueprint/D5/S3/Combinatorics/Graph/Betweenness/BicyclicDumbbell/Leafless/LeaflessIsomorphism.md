# Leafless bicyclic graphs and the triangle dumbbell

## Abstract

For every connected finite simple leafless bicyclic graph of order n at least ten, Goodman–Kruskal gamma for degree and betweenness is at least (10 minus n) divided by (n minus 2). Equality holds exactly for graphs isomorphic to the triangle dumbbell, which attains the bound at every such order.

**Theorem 1.1 (Leafless sharp bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessComposition.gamma_leafless_bicyclic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessComposition.gamma_leafless_bicyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

The degree sum leaves two units of excess above degree two. There is either one degree-four vertex or a pair of degree-three vertices. In the latter case the graph decomposes into two cycles joined by a path or three internally disjoint paths between the branch vertices.

Geodesic score comparisons yield bounds on the concordant and discordant counts in each case. The two-cycle case attains equality precisely when both end cycles are triangles.

**Theorem 1.2 (Canonical attainment).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessWitness.canonicalBarbell_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessWitness.canonicalBarbell_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

For every order n at least ten, the canonical graph consists of two triangles joined by a path. It is connected and leafless, has n plus one edges, and its gamma is (10 minus n) divided by (n minus 2).

**Theorem 1.3 (Equality up to isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism.gamma_leafless_bicyclic_eq_iff_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism.gamma_leafless_bicyclic_eq_iff_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Under the leafless connectivity, size and order hypotheses, equality in the bound is equivalent to the existence of an isomorphism onto the canonical triangle dumbbell.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessComposition.gamma_leafless_bicyclic`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism.gamma_leafless_bicyclic_eq_iff_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessWitness.canonicalBarbell_attains`

# Guo–Zhang Question 2 on the unnormalized Laplacian gap

## Abstract

A connected balanced bipartite graph exceeds the order-five projective plane's unnormalized Laplacian gap at the same vertex, edge and side counts.

**Definition 1.1 (The matched-count extremality claim).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.claim` (`✓ std3`).

*Citation.* Yuhan Guo and Dong Zhang (2025). *Finite projective planes meet spectral gaps*. DOI: [10.48550/arXiv.2509.06247](https://doi.org/10.48550/arXiv.2509.06247). URL: <https://arxiv.org/abs/2509.06247v2>.

*Commentary.*

Question 2 in arXiv:2509.06247v2, §4, p. 19 asks whether finite projective planes are extremal for the spectral gap from the average of eigenvalues of the unnormalized graph Laplacian. Here the Laplacian is the real degree matrix minus the real adjacency matrix. The center is the trace divided by the vertex count, or twice the edge count divided by the vertex count. The gap is the attained minimum absolute distance to this center over the real spectrum.

The Lean claim compares each finite projective plane incidence graph with every finite simple graph at the same vertex and edge counts, requiring both graphs to be connected and to admit balanced bipartitions with one side as large as the plane's point set. The unrestricted affirmative comparison would imply this claim.

**Theorem 1.2 (An order-five counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/guo-zhang-2025-question-2-laplacian-gap` (refuted) by `D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"guo-zhang-2025-question-2-laplacian-gap","declaration_gid":"D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yuhan Guo and Dong Zhang (2025). *Finite projective planes meet spectral gaps*. DOI: [10.48550/arXiv.2509.06247](https://doi.org/10.48550/arXiv.2509.06247). URL: <https://arxiv.org/abs/2509.06247v2>.

*Commentary.*

Every projective plane of order five gives a connected incidence graph with 31 vertices on each side and 186 edges. Its mean eigenvalue is 6. If B is the point-line incidence matrix, both Gram matrices have the form 5I plus the all-ones matrix. The block eigenvector equations give the lower bound √5 on distance to 6. A difference of two point coordinates yields an eigenvector attaining the bound after supplying its line component. A cyclic difference set on 31 labels certifies existence of an order-five plane.

The competitor has a complete bipartite core with six vertices on each side. Each of the 25 additional vertices on a side has three consecutive neighbors in the opposite core, wrapping modulo six. The graph is connected and balanced bipartite, with 62 vertices, 186 edges, and mean eigenvalue 6. Its peripheral block is 3I and the core block is bounded below by 12I. The block eigenvector equations exclude all real eigenvalues in the open interval (3,12). Two peripheral vertices with the same neighbors supply the eigenvalue 3 by taking the difference of their coordinate vectors. Its exact gap is 3, which exceeds √5.

Theorem 1's regular-class conclusion still holds by shifting the adjacency matrix by the common degree. Formalizing the proposed uniform family for orders at least five begins with uniform counts for the cyclic attachments.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.result`
- Dependency: [D5/S3/Geometry/FiniteGeometry/ProjectivePlaneIncidence](../../../Geometry/FiniteGeometry/ProjectivePlaneIncidence.md)

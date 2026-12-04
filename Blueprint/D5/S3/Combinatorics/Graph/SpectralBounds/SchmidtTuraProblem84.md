# Schmidt–Tura Problem 8.4

## Abstract

The order of a connected threshold graph bounds its number of positive distance eigenvalues.

**Definition 1.1 (Connected threshold graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.IsThreshold`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.IsThreshold` (`✓ std3`).

*Citation.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

The predicate allows a subsingleton vertex set. Its other branch uses a surjection onto an even positive number of cells indexed from zero. Two distinct vertices are adjacent exactly when the larger of their cell indices is odd.

For a creation sequence starting with zero and ending with one, assign each vertex the index of its maximal constant run. All runs are nonempty, their parity agrees with the sequence bit, and the later vertex belongs to the larger index or to the same run. Conversely, list the vertices of each cell in any order, then concatenate the lists in increasing cell order. Add an isolated vertex at every even cell and a dominating vertex at every odd cell. Surjectivity makes these cells exactly the maximal runs. The last cell is dominating, so the resulting graph is connected and has the prescribed adjacency.

**Definition 1.2 (Real distance matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.graphDistance`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.graphDistance` (`✓ std3`).

*Citation.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Each matrix entry is the natural shortest-path distance cast to the reals. A connected graph in the paper has a finite distance for every ordered vertex pair.

**Definition 1.3 (Strictly positive eigenvalues).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.positiveCount`

*Formalization.* `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.positiveCount` (`✓ std3`).

*Citation.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Filter the Hermitian matrix's indexed real eigenvalues by strict positivity. The index set carries the multiplicities.

**Theorem 1.4 (Distance matrix symmetry).**

Lean statement: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.graphDistance_hermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.graphDistance_hermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

Shortest-path distance in a simple undirected graph is symmetric.

**Theorem 1.5 (The order bound).**

$$\left(i_{+}\right)\left(D\left(G\right)\right) \le \lfloor\frac{n + 4}{6}\rfloor$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.problem84` (`✓ std3`). ∎

*Resolves.* `Problems/schmidt-tura-2026-problem-84` (proved) by `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.problem84`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"schmidt-tura-2026-problem-84","declaration_gid":"D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.problem84","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dionatan R. Schmidt and Fernando C. Tura (2026). *The inertia of the distance matrix of threshold graphs*. DOI: [10.48550/arXiv.2612.02794](https://doi.org/10.48550/arXiv.2612.02794). URL: <https://arxiv.org/abs/2612.02794v1>.

*Commentary.*

For every finite simple graph in any carrier universe satisfying the connected threshold cell predicate, the number of strictly positive distance eigenvalues is at most the natural-number quotient of the vertex count plus four by six. This quotient is the floor in Problem 8.4. The subsingleton branch has zero positive eigenvalues.

The cell representation gives the distance quadratic form on cell sums and the complementary negative directions. Completing squares and rescaling gives the positive part of Theorem 6.1(a) at zero directly. With k pairs of cells, the positive count of the dual tridiagonal form is the distance positive count plus k minus one. The dual diagonal consists of the cell sizes with two subtracted from each end, and its consecutive coupling is square root of two.

Write n for the vertex count and r for the number of nonpositive eigenvalues of the dual. Its diagonal has length 2k and sum n minus four, so its deficit is 6k minus n plus four. The tridiagonal bound gives at most 6r plus two. The positive-count identity gives r = k plus one minus the distance positive count. Combining these gives six times the distance positive count at most n plus four.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.IsThreshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.graphDistance`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.graphDistance_hermitian`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.positiveCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem84.problem84`
- Dependency: [D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit](ThresholdDualDeficit.md)

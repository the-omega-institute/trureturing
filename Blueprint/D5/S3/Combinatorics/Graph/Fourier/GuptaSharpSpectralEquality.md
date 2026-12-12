# Equality in the spectral edge-energy bound

## Abstract

Equality in the spectral edge-energy bound

Gupta, Ferguson, A. Iosevich, J. Iosevich, Tian and Song, Additive energy and Fourier complexity of graphs, arXiv:2610.31807v1, Definition 3.12 and Theorem 3.15. The vertices of G already carry their fixed labels in ZMod N, with N positive. The edge set for additive energy contains both ordered orientations of every edge. The sum of two ordered edges adds their first and second coordinates separately, all modulo N.

Let A be the zero-one adjacency matrix and F the unitary Fourier matrix. Its entry at (i,x) is the standard additive character at -ix divided by the square root of N. Evaluating stdAddChar_coe on integer representatives gives the paper's negative exponential. The paper's two-dimensional Fourier matrix F A F has entry (i,j) equal to entry (i,-j) of the Hermitian Fourier adjacency B = F A F*. The factor N in the unnormalized edge transform comes from the two factors of the square root of N.

**Definition 1.1 (Directed edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.directedEdges`

*Formalization.* `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.directedEdges` (`✓ std3`).

*Citation.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

In Definition 3.1, take the ordered pairs (x,y) such that x and y are adjacent in the fixed cyclic labeling. Both orientations belong to the set.

**Definition 1.2 (Additive energy of directed edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.edgeEnergy`

*Formalization.* `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.edgeEnergy` (`✓ std3`).

*Citation.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Definition 3.3 counts ordered quadruples of directed edges whose first pair and second pair have the same sum in ZMod N × ZMod N.

**Definition 1.3 (Fourier adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.fourierAdjacency`

*Formalization.* `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.fourierAdjacency` (`✓ std3`).

*Citation.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Section 4 defines the matrix B = F A F*, using the unitary transform with negative character exponent and complex zero-one adjacency.

**Definition 1.4 (Sharpness in a fixed labeling).**

Lean statement: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.Sharp`

*Formalization.* `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.Sharp` (`✓ std3`).

*Citation.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Definition 3.12 requires a positive number of undirected edges. The sum of entry norms of F A F divided by the square root of the sum of squared entry norms equals the sum of absolute adjacency eigenvalues divided by the square root of twice the number of undirected edges.

**Theorem 1.5 (The spectral equality criterion).**

$$\forall N \in Nat,\; [\mathrm{NeZero}\left(N\right)] \forall G \in \mathrm{SimpleGraph}\left(\mathrm{ZMod}\left(N\right)\right),\; [\mathrm{DecidableRel}\left(G.Adj\right)] \mathrm{edgeEnergy}\left(G\right) = N^{2} \cdot \mathrm{trace}\left((\mathrm{adjMatrix}\left(G, Nat\right))^{4}\right) \Leftrightarrow \mathrm{ColumnSparse}\left(\mathrm{fourierAdjacency}\left(G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.edgeEnergy_eq_trace_fourth_iff_columnSparse` (`✓ std3`). ∎

*Citation.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

For graphs with at least one edge, the proof of Theorem 3.15 around (3.8) identifies equality in the spectral bound with the nonzero entries of F A F occupying distinct rows and columns. Section 4 transfers the criterion to the Hermitian B = F A F* by the column permutation that negates the frequency index. Hermiticity makes column sparsity equivalent to sparsity of both rows and columns. In the Lean formulation, the edgeless case also satisfies the equivalence because the directed-edge energy, adjacency matrix and Fourier adjacency all vanish. Grouping edge pairs by their sum gives a counting function whose squared sum is additive energy. Its unnormalized Fourier transform is the square of the raw edge transform. Parseval and column negation give N squared times the sum of fourth powers of the entry norms of B. Unitary similarity preserves the trace of the fourth power. The excess over the entrywise fourth moment is a sum of nonnegative row cross-products and squared off-diagonal entries of B B*. A zero excess forces each row to have at most one nonzero entry. Conversely, column sparsity and Hermiticity make both sums vanish.

**Theorem 1.6 (The fixed-label sharpness equivalence).**

$$\forall N \in Nat,\; [\mathrm{NeZero}\left(N\right)] \forall G \in \mathrm{SimpleGraph}\left(\mathrm{ZMod}\left(N\right)\right),\; [\mathrm{DecidableRel}\left(G.Adj\right)] 0 < G.edgeFinset.card \Rightarrow \left(\mathrm{Sharp}\left(G\right) \Leftrightarrow \mathrm{edgeEnergy}\left(G\right) = N^{2} \cdot \mathrm{trace}\left((\mathrm{adjMatrix}\left(G, Nat\right))^{4}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.sharp_iff_spectralEquality` (`✓ std3`). ∎

*Citation.* Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song (2026). *Additive energy and Fourier complexity of graphs*. DOI: [10.48550/arXiv.2610.31807](https://doi.org/10.48550/arXiv.2610.31807). URL: <https://arxiv.org/abs/2610.31807v1>.

*Commentary.*

Theorem 3.15 states that equality in the spectral bound is equivalent to sharpness for a fixed labeling of a graph with at least one edge. Definition 3.12 equates the entrywise Fourier ratio with the sum of absolute adjacency eigenvalues divided by the square root of twice the number of edges. The squared entrywise 2-norm of F A F equals twice that edge count. The common positive denominator cancels. The spectral sign of B gives a unitary matrix whose trace pairing with B is its absolute eigenvalue sum. Equality in the entrywise bound forces every occupied position to match a unit-modulus entry of that unitary matrix, which permits at most one per column. Conversely, for sparse B the positive semidefinite square root of B* B is diagonal with diagonal entries the row sums of the moduli. Its trace is the absolute eigenvalue sum. The trace of A to the fourth can be taken over the natural numbers because the entries of A are zero or one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.Sharp`
- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.directedEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.edgeEnergy`
- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.edgeEnergy_eq_trace_fourth_iff_columnSparse`
- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.fourierAdjacency`
- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.sharp_iff_spectralEquality`
- Dependency: [D5/S3/Quantum/Dynamics/PolygonalFourierCouplings](../../../Quantum/Dynamics/PolygonalFourierCouplings.md)

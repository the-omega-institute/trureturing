# Equality in the spectral edge-energy bound

## Abstract

Equality in the spectral edge-energy bound

Gupta, Ferguson, A. Iosevich, J. Iosevich, Tian and Song, Additive energy and Fourier complexity of graphs, arXiv:2610.31807v1, Definition 3.12 and Theorem 3.15. The vertices of G already carry their fixed labels in ZMod N, with N positive. The edge set for additive energy contains both ordered orientations of every edge. The sum of two ordered edges adds their first and second coordinates separately, all modulo N.

Let A be the zero-one adjacency matrix and F the unitary Fourier matrix. Its entry at (i,x) is the standard additive character at -ix divided by the square root of N. Evaluating stdAddChar_coe on integer representatives gives the paper's negative exponential. The paper's two-dimensional Fourier matrix F A F has entry (i,j) equal to entry (i,-j) of the Hermitian Fourier adjacency B = F A F*. The factor N in the unnormalized edge transform comes from the two factors of the square root of N.

**Theorem 1.1 (The spectral equality criterion).**

$$\forall N \in Nat,\; [\mathrm{NeZero}\left(N\right)] \forall G \in \mathrm{SimpleGraph}\left(\mathrm{ZMod}\left(N\right)\right),\; [\mathrm{DecidableRel}\left(G.Adj\right)] \mathrm{edgeEnergy}\left(G\right) = N^{2} \cdot \mathrm{trace}\left((\mathrm{adjMatrix}\left(G, Nat\right))^{4}\right) \Leftrightarrow \mathrm{ColumnSparse}\left(\mathrm{fourierAdjacency}\left(G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.edgeEnergy_eq_trace_fourth_iff_columnSparse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Grouping edge pairs by their sum gives a counting function whose squared sum is additive energy. Its unnormalized Fourier transform is the square of the raw edge transform. Parseval and column negation therefore give N squared times the sum of fourth powers of the entry norms of B. Unitary similarity preserves the trace of the fourth power. The excess over the entrywise fourth moment is a sum of nonnegative row cross-products and squared off-diagonal entries of B B*. A zero excess forces each row to have at most one nonzero entry. Hermiticity transfers this to columns. Conversely, column sparsity and Hermiticity make both sums vanish.

**Theorem 1.2 (The fixed-label sharpness equivalence).**

$$\forall N \in Nat,\; [\mathrm{NeZero}\left(N\right)] \forall G \in \mathrm{SimpleGraph}\left(\mathrm{ZMod}\left(N\right)\right),\; [\mathrm{DecidableRel}\left(G.Adj\right)] 0 < G.edgeFinset.card \Rightarrow \left(\mathrm{Sharp}\left(G\right) \Leftrightarrow \mathrm{edgeEnergy}\left(G\right) = N^{2} \cdot \mathrm{trace}\left((\mathrm{adjMatrix}\left(G, Nat\right))^{4}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.sharp_iff_spectralEquality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Definition 3.12 equates the entrywise Fourier ratio with the sum of absolute adjacency eigenvalues divided by the square root of twice the number of edges. The squared entrywise 2-norm of F A F equals twice that edge count. The common positive denominator cancels. The spectral sign of B gives a unitary matrix whose trace pairing with B is its absolute eigenvalue sum. Equality in the entrywise bound forces every occupied position to match a unit-modulus entry of that unitary matrix, which permits at most one per column. Conversely, for sparse B the positive semidefinite square root of B* B is diagonal with diagonal entries the row sums of the moduli. Its trace is the absolute eigenvalue sum. The trace of A to the fourth can be taken over the natural numbers because the entries of A are zero or one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.edgeEnergy_eq_trace_fourth_iff_columnSparse`
- Truth anchor: `D5/S3/Combinatorics/Graph/Fourier/GuptaSharpSpectralEquality.sharp_iff_spectralEquality`
- Dependency: [D5/S3/Quantum/Dynamics/PolygonalFourierCouplings](../../../Quantum/Dynamics/PolygonalFourierCouplings.md)

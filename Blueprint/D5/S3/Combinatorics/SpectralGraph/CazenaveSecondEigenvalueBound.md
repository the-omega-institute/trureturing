# Cazenave's second-eigenvalue inequality

## Abstract

The square of the second largest Laplacian eigenvalue is at least four times the second largest adjacency eigenvalue plus one.

**Theorem 1.1 (Conjecture 6(ii)).**

$$\forall n \in \mathrm{Nat},\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n+2\right)\right),\; [\operatorname{DecidableRel}\left(G.\operatorname{Adj}\right)] G.\operatorname{Connected} \Rightarrow 4 \cdot \operatorname{CazenaveRandicSpectralBound}.\operatorname{adjEig}\left(G, 1\right)+1 \le (\operatorname{LinWangCaiBroomSpectralRatio}.\operatorname{lapEig}\left(G, 1\right))^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/CazenaveSecondEigenvalueBound.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cazenave (2026). *Lemmas and Conjectures in Spectral Graph Theory*. URL: <https://arxiv.org/abs/2611.03879v1>.

*Commentary.*

For a finite simple connected graph with at least two vertices, both spectra are ordinary real spectra in decreasing algebraic order with multiplicity. The positive and negative extrema of a signed adjacency eigenvector give disjoint stars whose leaf counts both bound the second adjacency eigenvalue. The integer leaf count strengthens the lower bound for the second Laplacian eigenvalue. For a second adjacency eigenvalue at most one, paths and a five-vertex tree give two-dimensional Laplacian Rayleigh bounds. The four-vertex path and cycle use an adjacency Rayleigh upper bound. Stars of order at least three attain equality. The two-vertex star has second adjacency eigenvalue minus one and second Laplacian eigenvalue zero, giving the strict inequality zero greater than minus three.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/CazenaveSecondEigenvalueBound.result`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/CazenaveRandicSpectralBound](CazenaveRandicSpectralBound.md)
- Dependency: [D5/S3/Combinatorics/SpectralGraph/LinWangCaiBroomSpectralRatio](LinWangCaiBroomSpectralRatio.md)

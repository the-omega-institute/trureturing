# Eccentricity eigenvalue density

## Abstract

Common eccentricity eigenvalues of connected cographs are dense in (−4, −2).

**Definition 1.1 (The two eccentricity matrices).**

$$\forall V \in \operatorname{Type},\; \forall m \in \operatorname{Bool},\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall u \in V,\; \forall v \in V,\; \operatorname{eccentricityMatrix}\left(m, G, u, v\right) = \operatorname{ite}\left((\operatorname{SimpleGraph}.\operatorname{dist}\left(G, u, v\right): \operatorname{ENat}) = \operatorname{ite}\left(m = \operatorname{true}, \operatorname{min}, \operatorname{max}\right)\left(\operatorname{SimpleGraph}.\operatorname{eccent}\left(G, u\right), \operatorname{SimpleGraph}.\operatorname{eccent}\left(G, v\right)\right), \operatorname{distanceMatrix}\left(G, u, v\right), 0\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.eccentricityMatrix` (`✓ std3`).

*Citation.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. DOI: [10.48550/arXiv.2611.06981](https://doi.org/10.48550/arXiv.2611.06981). URL: <https://arxiv.org/html/2611.06981v1#S14.Thmtheorem3>.

*Commentary.*

Section 2 of the survey retains the shortest-path distance when it equals the maximum of the two vertex eccentricities. The Boolean false selects this rule. True selects the minimum rule used in the standard eccentricity matrix. The vertex eccentricity is the supremum of extended distances, and the entry uses the real shortest-path distance.

**Definition 1.2 (Density in every strict subinterval).**

$$\operatorname{claim} = (\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; (-4 < a) \Rightarrow ((a < b) \Rightarrow ((b < -2) \Rightarrow (\exists V \in \operatorname{Type},\; \exists finite \in \operatorname{Fintype}\left(V\right),\; \exists G \in \operatorname{SimpleGraph}\left(V\right),\; \exists lambda \in \mathbb{R},\; \exists v \in V \to \mathbb{R},\; (\operatorname{SimpleGraph}.\operatorname{Connected}\left(G\right)) \land ((\operatorname{P4Free}\left(G\right)) \land ((a < lambda) \land ((lambda < b) \land ((v \neq 0) \land ((letI := finite; (\operatorname{Matrix}.\operatorname{mulVec}\left(\operatorname{eccentricityMatrix}\left(\operatorname{false}, G\right), v\right) = \operatorname{HSMul}.\operatorname{hSMul}\left(lambda, v\right)) \land (\operatorname{Matrix}.\operatorname{mulVec}\left(\operatorname{eccentricityMatrix}\left(\operatorname{true}, G\right), v\right) = \operatorname{HSMul}.\operatorname{hSMul}\left(lambda, v\right))))))))))))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. DOI: [10.48550/arXiv.2611.06981](https://doi.org/10.48550/arXiv.2611.06981). URL: <https://arxiv.org/html/2611.06981v1#S14.Thmtheorem3>.

*Commentary.*

Open Problem 14.3 asks for the sharp eigenvalue-free interval between −1−√2 and −2. For every strict subinterval of (−4, −2), the claim supplies a finite simple connected graph with no induced four-vertex path, a real eigenvalue strictly inside the subinterval and one nonzero real vector satisfying both matrix equations.

**Theorem 1.3 (Common eigenvalues in the negative band).**

$$\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; (-4 < a) \Rightarrow ((a < b) \Rightarrow ((b < -2) \Rightarrow (\exists V \in \operatorname{Type},\; \exists finite \in \operatorname{Fintype}\left(V\right),\; \exists G \in \operatorname{SimpleGraph}\left(V\right),\; \exists lambda \in \mathbb{R},\; \exists v \in V \to \mathbb{R},\; (\operatorname{SimpleGraph}.\operatorname{Connected}\left(G\right)) \land ((\operatorname{P4Free}\left(G\right)) \land ((a < lambda) \land ((lambda < b) \land ((v \neq 0) \land ((letI := finite; (\operatorname{Matrix}.\operatorname{mulVec}\left(\operatorname{eccentricityMatrix}\left(\operatorname{false}, G\right), v\right) = \operatorname{HSMul}.\operatorname{hSMul}\left(lambda, v\right)) \land (\operatorname{Matrix}.\operatorname{mulVec}\left(\operatorname{eccentricityMatrix}\left(\operatorname{true}, G\right), v\right) = \operatorname{HSMul}.\operatorname{hSMul}\left(lambda, v\right)))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.result` (`✓ std3`). ∎

*Resolves.* `Problems/manna-mandal-tura-2026-cograph-eccentricity-density` (proved) by `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"manna-mandal-tura-2026-cograph-eccentricity-density","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*. DOI: [10.48550/arXiv.2611.06981](https://doi.org/10.48550/arXiv.2611.06981). URL: <https://arxiv.org/html/2611.06981v1#S14.Thmtheorem3>.

*Commentary.*

Let X be the join of a singleton with s isolated vertices and r disjoint edges. Join an outer singleton to two disjoint copies of X to form G. Disjoint union and addition of a universal vertex preserve the absence of an induced four-vertex path. The outer vertex makes G connected and has eccentricity one. Every vertex in either copy has eccentricity two, as witnessed by the opposite copy.

Inside each copy the two eccentricity matrices have the same block 2(J−I−A(X)), and across the copies both have block 2J. The outer row has equal entries on both copies, zero in the maximum rule and one in the minimum rule. Thus on a vector with opposite copy coordinates and zero outer coordinate, both matrices act by −2(I+A(X)) on the first copy and its negative on the second.

For a root x in (0,1) of f(x)=x²(x−1)+s(1−x)−2rx, the adjacency eigenvector on X has cell values x(x−1), x−1 and x at the inner singleton, isolates and edge endpoints. Its inner singleton value is nonzero. Given 0<c<d<1, put α=2c/(1−c) and β=2d/(1−d). Choose a positive integer r with r(β−α)>2 and s=floor(rα+1)+1. Then f(c)>0>f(d), giving a root strictly inside (c,d). With c=(−2−b)/2 and d=(−2−a)/2, the shared eigenvalue −2−2x is strictly inside (a,b).

Since −4<−1−√2<−2, every nonempty open subinterval of the published band contains such an eigenvalue for the survey's maximum rule. The same graph and vector also settle the minimum-matrix version for general connected cographs.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.claim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.eccentricityMatrix`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity.result`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraCographDistanceGapRefutation](../MannaMandalTuraCographDistanceGapRefutation.md)

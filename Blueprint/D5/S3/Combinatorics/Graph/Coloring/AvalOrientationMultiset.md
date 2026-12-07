# Aval–Djenabou–McNamara Question 5.5

## Abstract

The orientation multiset determines a finite tree.

**Theorem 1.1 (Full coefficients and finite palettes give the same multiset comparison).**

$$\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall H \in \operatorname{SimpleGraph}\left(W\right),\; \operatorname{paperMultiset}\left(G\right) = \operatorname{paperMultiset}\left(H\right) \Leftrightarrow \operatorname{orientationMultiset}\left(G\right) = \operatorname{orientationMultiset}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset.paperMultiset_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Aval, Karimatou Djenabou, Peter R. W. McNamara (2023). *Quasisymmetric functions distinguishing trees*. DOI: [10.5802/alco.273](https://doi.org/10.5802/alco.273). URL: <https://alco.centre-mersenne.org/articles/10.5802/alco.273/>.

*Commentary.*

Any coloring contributing to a fixed monomial uses only colors in that monomial. Padding a finite profile gives the same fiber count and every finitely supported profile is padded from some initial palette. Both directions preserve multiplicity.

**Theorem 1.2 (The orientation multiset determines a finite tree).**

$$\forall V \in Type,\; \forall W \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{Fintype}\left(W\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall H \in \operatorname{SimpleGraph}\left(W\right),\; \operatorname{IsTree}\left(G\right) \Rightarrow \left(\operatorname{IsTree}\left(H\right) \Rightarrow \left(\operatorname{paperMultiset}\left(G\right) = \operatorname{paperMultiset}\left(H\right) \Rightarrow \operatorname{Nonempty}\left(\operatorname{GraphIso}\left(G, H\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset.result` (`✓ std3`). ∎

*Resolves.* `Problems/aval-djenabou-mcnamara-2023-orientation-multiset` (proved) by `D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aval-djenabou-mcnamara-2023-orientation-multiset","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jean-Christophe Aval, Karimatou Djenabou, Peter R. W. McNamara (2023). *Quasisymmetric functions distinguishing trees*. DOI: [10.5802/alco.273](https://doi.org/10.5802/alco.273). URL: <https://alco.centre-mersenne.org/articles/10.5802/alco.273/>.

*Commentary.*

Choose a root and orient the first tree away from it. Multiset equality supplies a matching orientation of the second tree. The highest ascent coefficient detects its unique source and gives equality of strict rooted coefficient tables. The resulting isomorphism of ancestor orders preserves covers and hence the original edges.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset.paperMultiset_eq_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset.result`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial](RootedColoringPolynomial.md)

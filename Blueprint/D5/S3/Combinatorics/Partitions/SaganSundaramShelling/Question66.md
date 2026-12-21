# Sagan–Sundaram’s shellability question

## Abstract

The remainder-one ordered-partition poset has a pure shelling for every positive modulus.

**Theorem 1.1 (Pure shellability of the remainder-one order complex).**

$$\forall d \in \mathbb{N},\; \forall n \in \mathbb{N},\; 0 < d \Rightarrow \operatorname{PureShellable}\left(\operatorname{K}\left(d, n\right), \operatorname{R}\left(d, n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.question66_pure_shellable` (`✓ std3`). ∎

*Resolves.* `Problems/sagan-sundaram-2026-question-6-6` (proved) by `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.question66_pure_shellable`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sagan-sundaram-2026-question-6-6","declaration_gid":"D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.question66_pure_shellable","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For a positive integer d and every natural n, take the ordered partitions of the ground set of size n in which all nonempty blocks have size one modulo d. Order them by adjacent coarsening and adjoin a bottom.

K is the chain complex after deleting the bottom and any genuine greatest element, with the empty face included. For n = 0 its facet cardinality R is zero. For n = k + 1, R is the integer quotient of k by d when n is one modulo d, and that quotient plus one otherwise.

PureShellable means that the facets have a finite nonempty enumeration in which every facet has cardinality R. For every earlier facet F and later facet G, there is a facet H before G and a vertex in G outside F such that deleting that vertex from G gives the intersection of G and H.

Start with the lexicographic singleton atoms and recursively put covers over earlier siblings first. This recovers a shelling by lexicographic comparison of ascending cover paths. When the one-block partition exists use it as top. Otherwise adjoin a top for the path comparison and delete it, retaining every native maximal partition as a vertex.

The facet cardinality is zero exactly when n is at most one. The empty face is then the sole facet, including for n = 0. The shelling gives an affirmative answer to Question 6.6 under the paper’s proper-part convention for bounded posets.

**Theorem 1.2 (Pure shellability of the full native order complex).**

$$\forall d \in \mathbb{N},\; \forall n \in \mathbb{N},\; 0 < d \Rightarrow \operatorname{PureShellable}\left(\operatorname{L}\left(d, n\right), \operatorname{T}\left(d, n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.question66_full_pure_shellable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For every positive integer d and natural n, the chain complex of all vertices of the native poset, including the fresh bottom, has a pure shelling. When n = k + 1 the common facet cardinality is the integer quotient of k by d plus two. When n = 0 the complex is the single bottom vertex and its facet has cardinality one.

The full complex L has facet cardinality T as above. It restores the genuine top when it exists and the fresh bottom by adding a comparable vertex to every facet. This preserves the facet exchange. The auxiliary top used in the unbounded case is never a native vertex. For positive ground size this settles the full source poset, as well as the proper-part version in the bounded-poset convention. At n = 0 the reduced complex has the sole empty facet by our convention.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.question66_full_pure_shellable`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramShelling/Question66.question66_pure_shellable`
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneOrdering](RemainderOneOrdering.md)
- Dependency: [D5/S3/Combinatorics/Poset/ProperOrderComplexShelling](../../Poset/ProperOrderComplexShelling.md)

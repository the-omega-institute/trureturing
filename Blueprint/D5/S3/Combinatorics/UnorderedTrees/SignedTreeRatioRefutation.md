# Consecutive ratios of signed rooted-tree counts

## Abstract

A decrease from 3 to 7/3 refutes global monotonicity of the signed rooted-tree ratios.

**Definition 1.1 (The signed rooted-tree quotient).**

$$\forall n \in \mathbb{N},\; \operatorname{PaperTrees}\left(n\right) = \operatorname{Quotient}\left(\operatorname{EdgeSigned}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{ReflTransGen}\left(Move\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.PaperTrees` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

The vertex set is Fin n. Every nonroot vertex records the sign of its edge to its parent. The root carries a fixed dummy sign. The quotient is by finite chains of signed rooted isomorphisms and single-vertex flips. A flip changes all signs on edges to the children of the chosen vertex and leaves its incoming edge alone.

**Definition 1.2 (Equivalence with the recursive codes).**

$$\forall n \in \mathbb{N},\; \operatorname{paperTreesEquivClasses}\left(n\right): \operatorname{PaperTrees}\left(n\right) \equiv \operatorname{Classes}\left(n\right)$$

*Formalization.* `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.paperTreesEquivClasses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

The encoding records the two child forests as an unordered pair of multisets. Child occurrences retain multiplicity. Realization makes a new root and one copy of each child occurrence. Every labeled tree can be realized from a presentation of height at most n, since the parent path to the root has distinct vertices. A signed isomorphism after parent flips restricts to matched child subtrees and either preserves or swaps the two sign bins at the root. Conversely, matching the bins and their child codes builds such an isomorphism and a flip mask. The equivalence preserves the vertex count.

**Definition 1.3 (Counting the orbits).**

$$\forall n \in \mathbb{N},\; \operatorname{t}\left(n\right) = \operatorname{NatCard}\left(\operatorname{PaperTrees}\left(n\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.t` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

The count is the cardinality of the source quotient. To compute it, recursively list both child forests for each split of the size left after the root, filter by vertex count, and count each unordered pair only once.

**Definition 1.4 (Consecutive ratios).**

$$\forall i \in \mathbb{N},\; \operatorname{ratio}\left(i\right) = \frac{\operatorname{t}\left(i+2\right)}{\operatorname{t}\left(i+1\right)}$$

*Formalization.* `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.ratio` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

The quotient is taken in the rationals. Index zero gives t₂/t₁. In the indexing of Question 4.5, the numerator has index i + 2.

**Definition 1.5 (Global weak monotonicity).**

$$claim \Leftrightarrow \left(\forall i \in \mathbb{N},\; \forall j \in \mathbb{N},\; i \le j \Rightarrow \operatorname{ratio}\left(i\right) \le \operatorname{ratio}\left(j\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.claim` (`✓ std3`).

*Citation.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

This is the weak reading of the increasing condition for the connected-tree sequence in Question 4.5.

**Theorem 1.6 (The tree ratios decrease from index one to index two).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

Table 1 gives t₂ = 1, t₃ = 3, and t₄ = 7. The formal proof derives the same counts by exhaustive enumeration and the size-preserving equivalence with the source quotient. Thus the ratio at index 2 is 7/3, strictly below 3 at index 1. The same decrease also rules out global strict increase.

The forest-ratio monotonicity clause, the upper bound of 4 for either sequence, and eventual monotonicity are separate statements.

## References

- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.PaperTrees`
- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.paperTreesEquivClasses`
- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.ratio`
- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.result`
- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.t`
- Dependency: [D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses](SignedTreeClasses.md)

# Recursive codes of signed rooted trees

## Abstract

Bounded signed rooted trees admit recursive unordered codes that preserve vertex count.

**Definition 1.1 (Recursive code).**

$$\forall h \in \mathbb{N},\; \operatorname{toClass}\left(h\right): \operatorname{SignedTree}\left(h\right) \to \operatorname{TreeClass}\left(h\right)$$

*Formalization.* `D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses.toClass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

A presentation gives each vertex a list of positive and a list of negative children. The height bound counts vertices along a root-to-leaf path. The code replaces the two lists with multisets of child codes and takes their unordered pair, allowing repetitions in each multiset and equal bins.

**Theorem 1.2 (Code equality classifies the generating moves).**

$$\forall h \in \mathbb{N},\; \forall x \in \operatorname{SignedTree}\left(h\right),\; \forall y \in \operatorname{SignedTree}\left(h\right),\; \operatorname{toClass}\left(h, x\right) = \operatorname{toClass}\left(h, y\right) \Leftrightarrow \operatorname{ReflTransGen}\left(\operatorname{LocalStep}\left(h\right), x, y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses.toClass_eq_iff_moves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

A move reorders branches within their sign bins, swaps the bins at the root, or acts recursively in a positive child. To act in a negative child, swap the root bins, perform the child move, and swap the bins back. Equal codes give an alignment of the bins. Match the occurrences in each aligned bin, then apply the corresponding child moves and reorder within the bins.

**Definition 1.3 (Sized presentations and sized codes).**

$$\forall n \in \mathbb{N},\; \operatorname{orbitsEquivClasses}\left(n\right): \operatorname{Quotient}\left(\operatorname{sizedLocalSetoid}\left(n\right)\right) \equiv \operatorname{Classes}\left(n\right)$$

*Formalization.* `D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses.orbitsEquivClasses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yunhyung Cho, Eunjeong Lee, Mikiya Masuda, and Seonjeong Park (2021). *On the Enumeration of Fano Bott Manifolds*. DOI: [10.48550/arXiv.2106.12788](https://doi.org/10.48550/arXiv.2106.12788). URL: <https://arxiv.org/abs/2106.12788v1>.

*Commentary.*

The code preserves vertex count. To build a presentation of a code, choose an ordering of the two bins and of the multiset occurrences in each bin, then recursively realize the child codes. Thus every code of height bound n and size n represents a class of n-vertex presentations of the same height bound.

## References

- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses.orbitsEquivClasses`
- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses.toClass`
- Truth anchor: `D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses.toClass_eq_iff_moves`
- Dependency: [D5/S3/Combinatorics/UnorderedTrees/ParentTree](ParentTree.md)

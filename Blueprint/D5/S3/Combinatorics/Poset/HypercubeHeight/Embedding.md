# Induced embeddings in finite Boolean lattices

## Abstract

Induced embeddings in finite Boolean lattices

**Definition 1.1 (Least maximum image size).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.hStar`

*Formalization.* `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.hStar` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Tomáš Flídr, Maria-Romina Ivan, Sean Jaffe (2025). *Optimal embeddings of posets in hypercubes*. DOI: [10.1016/j.disc.2026.115316](https://doi.org/10.1016/j.disc.2026.115316). URL: <https://arxiv.org/abs/2509.26630v2>.

*Commentary.*

An admissible bound h requires a finite coordinate count n and an order embedding into the inclusion order on subsets of Fin n whose image sets all have size at most h. Principal downsets supply an embedding, and the minimum is attained. Restricting to the union of the images bounds the minimum ambient coordinate count by the size of that union.

**Theorem 1.2 (Height of an ordinal sum).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.height_ordinalSum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.height_ordinalSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tomáš Flídr, Maria-Romina Ivan, Sean Jaffe (2025). *Optimal embeddings of posets in hypercubes*. DOI: [10.1016/j.disc.2026.115316](https://doi.org/10.1016/j.disc.2026.115316). URL: <https://arxiv.org/abs/2509.26630v2>.

*Acknowledgement.* Paul Bastide, Jędrzej Hodor, Hoang La, William T. Trotter (2025). *Cube height, cube width and related extremal problems for posets*. DOI: [10.48550/arXiv.2510.00928](https://doi.org/10.48550/arXiv.2510.00928). URL: <https://arxiv.org/abs/2510.00928v1>.

*Commentary.*

For a nonempty upper summand and a lower summand with no greatest element, the minimum height is the lower summand's 2-dimension plus the upper summand's minimum height. Delete the union of all lower images in the lower-bound proof. On the constructive side use all lower coordinates in each upper image. An empty lower summand is allowed.

**Theorem 1.3 (Chain suffix decomposition).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.exists_chainSuffix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.exists_chainSuffix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tomáš Flídr, Maria-Romina Ivan, Sean Jaffe (2025). *Optimal embeddings of posets in hypercubes*. DOI: [10.1016/j.disc.2026.115316](https://doi.org/10.1016/j.disc.2026.115316). URL: <https://arxiv.org/abs/2509.26630v2>.

*Acknowledgement.* Paul Bastide, Jędrzej Hodor, Hoang La, William T. Trotter (2025). *Cube height, cube width and related extremal problems for posets*. DOI: [10.48550/arXiv.2510.00928](https://doi.org/10.48550/arXiv.2510.00928). URL: <https://arxiv.org/abs/2510.00928v1>.

*Commentary.*

Repeatedly remove the greatest element while one exists. If the suffix has length t ≥ 1, the remainder R has no greatest element and may be empty.

**Theorem 1.4 (Chain with one isolated point).**

Lean statement: `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.height_L`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.height_L` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tomáš Flídr, Maria-Romina Ivan, Sean Jaffe (2025). *Optimal embeddings of posets in hypercubes*. DOI: [10.1016/j.disc.2026.115316](https://doi.org/10.1016/j.disc.2026.115316). URL: <https://arxiv.org/abs/2509.26630v2>.

*Commentary.*

The Lean block L k consists of a chain with k + 1 points and one isolated point. Its height is k + 1. Thus m = k + 2 in the size-indexed notation Lₘ and the first case L₂ is the two-element antichain.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.exists_chainSuffix`
- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.hStar`
- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.height_L`
- Truth anchor: `D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding.height_ordinalSum`

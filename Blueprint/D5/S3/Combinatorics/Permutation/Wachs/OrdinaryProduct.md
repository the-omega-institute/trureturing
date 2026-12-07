# Ordinary Wachs block coordinates

## Abstract

The ordinary Wachs window hull maps to the product of a permutation orbit hull and a cube.

The inverse positions of each consecutive value pair form an edge of the position path. They partition the path into pairs. The first position forces the first pair, and the same argument applies to the remaining path. Thus a window is specified by a permutation of the blocks and an orientation of each block.

**Theorem 1.1 (Exact generator image).**

$$\forall m \in \mathbb{N},\; \operatorname{image}\left(\operatorname{T}\left(m\right), \operatorname{G}\left(m\right)\right) = \operatorname{A}\left(m\right)\times \operatorname{C}\left(m\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/OrdinaryProduct.generator_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

G denotes the ordinary generators. T takes the mean and the second entry minus the first entry of each consecutive position pair. A consists of permutations of the increasing block means 3/2, 7/2, and so on, and C consists of all orientation sign vectors. The block permutation and the orientations can be recovered from every point of the stated product.

**Theorem 1.2 (Exact hull image).**

$$\forall m \in \mathbb{N},\; \operatorname{image}\left(\operatorname{T}\left(m\right), \operatorname{P}\left(m\right)\right) = \operatorname{conv}\left(\operatorname{A}\left(m\right)\right)\times \operatorname{conv}\left(\operatorname{C}\left(m\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/OrdinaryProduct.polytope_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Here P is the convex hull of G. The affine equivalence commutes with convex hull, and the convex hull of the Cartesian product of A and C is the product of their convex hulls.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/OrdinaryProduct.generator_image`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/OrdinaryProduct.polytope_image`

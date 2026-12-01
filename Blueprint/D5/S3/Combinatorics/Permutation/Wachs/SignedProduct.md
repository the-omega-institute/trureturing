# Signed Wachs block coordinates

## Abstract

The signed Wachs window hull has independent signed block means and cube corners.

Adjacent nonzero integer positions have the same sign. Sign equivariance therefore induces a matching of the positive-position path. Its blocks are forced by the endpoints. Each block has a value label, a common sign, and an orientation.

**Theorem 1.1 (Exact signed generator image).**

$$\forall m \in \mathbb{N},\; \operatorname{image}\left(\operatorname{T}\left(m\right), \operatorname{G}\left(m\right)\right) = \operatorname{A}\left(m\right)\times \operatorname{C}\left(m\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/SignedProduct.image_generators` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

G denotes the signed generators, and T is the linear pair mean and difference map. A is the full signed orbit of the positive block means and C consists of the cube corners. After choosing the mean permutation and signs, the orientation of each block realizes its prescribed difference independently. The integer window entries are signed labels, the means are signed permutations of 3/2, 7/2, and so on, and the difference is the XOR of the common sign and the within-block orientation expressed as plus or minus one.

**Theorem 1.2 (Exact signed hull image).**

$$\forall m \in \mathbb{N},\; \operatorname{image}\left(\operatorname{T}\left(m\right), \operatorname{P}\left(m\right)\right) = \operatorname{conv}\left(\operatorname{A}\left(m\right)\right)\times \operatorname{conv}\left(\operatorname{C}\left(m\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Wachs/SignedProduct.convexHull_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti; Paolo Sentinelli (2024). *Wachs permutations, Bruhat order and weak order*. DOI: [10.1016/j.ejc.2023.103804](https://doi.org/10.1016/j.ejc.2023.103804). URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Here P is the convex hull of G. The linear equivalence commutes with convex hull. The signed block-mean orbit and the difference cube have independent choices, so their full hull is the Cartesian product.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/SignedProduct.convexHull_product`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Wachs/SignedProduct.image_generators`

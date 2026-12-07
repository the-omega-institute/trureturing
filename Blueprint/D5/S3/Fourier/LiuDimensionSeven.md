# Liu's dimension-seven extremal support

## Abstract

The minimum full Fourier support in dimension seven is twenty.

**Definition 1.1 (Fourier support size).**

$$\forall f \in (\operatorname{Fin}\left(7\right) \to \operatorname{ZMod}\left(2\right)) \to \operatorname{ZMod}\left(3\right),\; \operatorname{sparsity}\left(f\right) = \operatorname{card}\left(\{u\in(\operatorname{Fin}\left(7\right) \to \operatorname{ZMod}\left(2\right))\mid\widehat{f}(u) \ne 0\}\right)$$

*Formalization.* `D5/S3/Fourier/LiuDimensionSeven.sparsity` (`✓ std3`).

*Citation.* Chao Liu (2026). *Davenport constants with growing binary rank*. DOI: [10.48550/arXiv.2610.38447](https://doi.org/10.48550/arXiv.2610.38447). URL: <https://arxiv.org/abs/2610.38447v1>.

*Commentary.*

The normalized Fourier transform uses the character with exponent given by the binary dot product. The sum and the normalization are in ZMod 3. The support ranges over the entire frequency space.

**Definition 1.2 (Unique zero).**

$$\forall f \in (\operatorname{Fin}\left(7\right) \to \operatorname{ZMod}\left(2\right)) \to \operatorname{ZMod}\left(3\right),\; \operatorname{UniqueZero}\left(f\right) \Leftrightarrow \left(\forall x \in \operatorname{Fin}\left(7\right) \to \operatorname{ZMod}\left(2\right),\; \operatorname{f}\left(x\right) = 0 \Leftrightarrow x = 0\right)$$

*Formalization.* `D5/S3/Fourier/LiuDimensionSeven.UniqueZero` (`✓ std3`).

*Citation.* Chao Liu (2026). *Davenport constants with growing binary rank*. DOI: [10.48550/arXiv.2610.38447](https://doi.org/10.48550/arXiv.2610.38447). URL: <https://arxiv.org/abs/2610.38447v1>.

*Commentary.*

The function vanishes exactly at the zero vector.

**Theorem 1.3 (Exact dimension-seven minimum).**

$$\operatorname{IsLeast}\left(\{n\in\mathbb{N}\mid\exists f \in (\operatorname{Fin}\left(7\right) \to \operatorname{ZMod}\left(2\right)) \to \operatorname{ZMod}\left(3\right),\; \operatorname{UniqueZero}\left(f\right) \land \operatorname{sparsity}\left(f\right) = n\}, 20\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/LiuDimensionSeven.nu_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Chao Liu (2026). *Davenport constants with growing binary rank*. DOI: [10.48550/arXiv.2610.38447](https://doi.org/10.48550/arXiv.2610.38447). URL: <https://arxiv.org/abs/2610.38447v1>.

*Commentary.*

For a function with a unique zero, Liu's signed-pair argument gives support size congruent to two modulo three and a weighted count of at least 254 pairs. A support size below twenty is at most seventeen, for which the weighted count is at most 208.

The attaining spectrum has coefficient minus one on the multiplication graph in three copies of the four-element field and coefficient one on the four-point coset in the other binary slice. The graph contains frequency zero. The two sets are disjoint and have sizes sixteen and four. Fourier inversion identifies these as the coefficients of the witness.

Character orthogonality reduces the inverse sum over the multiplication graph to a sum indexed by solutions of a two-by-two linear system. When the third dual coordinate is nonzero, the system has determinant one, so exactly one graph term survives and the coset sum vanishes. When that coordinate is zero, the graph sum equals one if the first two dual coordinates vanish and zero otherwise. The coset contributes the sign of the last bit. The two sums cancel exactly at the zero vector.

## References

- Truth anchor: `D5/S3/Fourier/LiuDimensionSeven.UniqueZero`
- Truth anchor: `D5/S3/Fourier/LiuDimensionSeven.nu_seven`
- Truth anchor: `D5/S3/Fourier/LiuDimensionSeven.sparsity`

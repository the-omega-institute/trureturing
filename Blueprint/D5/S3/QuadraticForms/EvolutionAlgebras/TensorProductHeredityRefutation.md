# Tensor products and intrinsic evolution subalgebras

## Abstract

The tensor product of hereditary evolution algebras can fail to be hereditary.

**Definition 1.1 (tensorProduct).**

$$\forall (K : \operatorname{Type}), ([\operatorname{Field}\left(K\right)] \forall (V : \operatorname{Type}), ([\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall (W : \operatorname{Type}), ([\operatorname{AddCommGroup}\left(W\right)] [\operatorname{Module}\left(K, W\right)] \forall (\mu : \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right)), (\forall (\nu : \operatorname{LinearMap}\left(K, W, \operatorname{LinearMap}\left(K, W, W\right)\right)), (\forall (x : V), (\forall (y : W), (\forall (u : V), (\forall (v : W), (\operatorname{tensorProduct}\left(\mu, \nu, \operatorname{TensorProduct}.\operatorname{tmul}\left(K, x, y\right), \operatorname{TensorProduct}.\operatorname{tmul}\left(K, u, v\right)\right) = \operatorname{TensorProduct}.\operatorname{tmul}\left(K, \mu\left(x, u\right), \nu\left(y, v\right)\right))))))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.tensorProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The two factor multiplications induce a bilinear multiplication on the algebraic tensor product over K. Mathlib's TensorProduct.map₂ uses the tensor product of linear maps and the universal property to extend the displayed pure-tensor identity to arbitrary tensors.

**Definition 1.2 (claim).**

$$\operatorname{claim} = \forall (K : \operatorname{Type}), ([\operatorname{Field}\left(K\right)] \forall (m : \mathbb{N}), (\forall (n : \mathbb{N}), (\forall (\mu : \operatorname{LinearMap}\left(K, (\operatorname{Fin}\left(m\right) \to K), \operatorname{LinearMap}\left(K, (\operatorname{Fin}\left(m\right) \to K), (\operatorname{Fin}\left(m\right) \to K)\right)\right)), (\forall (\nu : \operatorname{LinearMap}\left(K, (\operatorname{Fin}\left(n\right) \to K), \operatorname{LinearMap}\left(K, (\operatorname{Fin}\left(n\right) \to K), (\operatorname{Fin}\left(n\right) \to K)\right)\right)), ((\operatorname{DerivationAnnihilatorObstruction}.\operatorname{IsEvolutionAlgebra}\left(\mu\right)) \Rightarrow ((\operatorname{DerivationAnnihilatorObstruction}.\operatorname{IsEvolutionAlgebra}\left(\nu\right)) \Rightarrow ((\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\mu\right)) \Rightarrow ((\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\nu\right)) \Rightarrow (\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\operatorname{tensorProduct}\left(\mu, \nu\right)\right))))))))))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.claim` (`✓ std3`).

*Citation.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Question 12 in section 2.2.2 asks “Is this property detected by the graphs? Is it preserved by tensor products and direct sums?” The formula selects tensor-product preservation. The field is arbitrary, and the coordinate spaces represent all finite dimensions, including zero. Each evolution algebra has commutative bilinear multiplication and an actual natural basis, whose distinct vectors have zero mixed products. Heredity requires every multiplication-closed linear subspace, including the whole space and zero, to have its own natural basis for the inherited multiplication.

**Theorem 1.3 (result).**

$$\neg (\forall (K : \operatorname{Type}), ([\operatorname{Field}\left(K\right)] \forall (m : \mathbb{N}), (\forall (n : \mathbb{N}), (\forall (\mu : \operatorname{LinearMap}\left(K, (\operatorname{Fin}\left(m\right) \to K), \operatorname{LinearMap}\left(K, (\operatorname{Fin}\left(m\right) \to K), (\operatorname{Fin}\left(m\right) \to K)\right)\right)), (\forall (\nu : \operatorname{LinearMap}\left(K, (\operatorname{Fin}\left(n\right) \to K), \operatorname{LinearMap}\left(K, (\operatorname{Fin}\left(n\right) \to K), (\operatorname{Fin}\left(n\right) \to K)\right)\right)), ((\operatorname{DerivationAnnihilatorObstruction}.\operatorname{IsEvolutionAlgebra}\left(\mu\right)) \Rightarrow ((\operatorname{DerivationAnnihilatorObstruction}.\operatorname{IsEvolutionAlgebra}\left(\nu\right)) \Rightarrow ((\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\mu\right)) \Rightarrow ((\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\nu\right)) \Rightarrow (\operatorname{DirectSumHeredityRefutation}.\operatorname{Hereditary}\left(\operatorname{tensorProduct}\left(\mu, \nu\right)\right)))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kmv-q12-tensor-heredity` (refuted) by `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kmv-q12-tensor-heredity","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over the field with two elements take both factors with coordinate basis e₀, e₁, zero mixed products and both squares equal to e₀ + e₁. The whole factor has this natural basis, and every proper subspace has dimension at most one. In the tensor basis ordered as (0,0), (0,1), (1,0), (1,1), multiplication is the coordinate dot product times the tensor w = (e₀ + e₁) ⊗ (e₀ + e₁), whose coordinates are all one. The kernel of the coordinate sum is closed because w belongs to it. Every square in that kernel vanishes. The vectors with coordinates (1,1,0,0) and (0,1,1,0) have product w, which is nonzero. In a natural basis all mixed products would vanish as well, so bilinearity would make the product identically zero.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.claim`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.result`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation.tensorProduct`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DirectSumHeredityRefutation](DirectSumHeredityRefutation.md)

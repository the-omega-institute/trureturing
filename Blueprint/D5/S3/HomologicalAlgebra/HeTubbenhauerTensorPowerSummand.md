# He–Tubbenhauer Conjecture 3A.2

## Abstract

A tensor power of an identity-reflecting representation of a finite monoid has a nonzero invariant direct summand on which every nonunit acts by zero.

**Definition 1.1 (A direct summand extended by zero from the units).**

$$\forall (k: Type), \forall (M: Type), \forall (V: Type), [\operatorname{Field}\left(k\right)] [\operatorname{Monoid}\left(M\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(k, V\right)] \forall (rho: \operatorname{Representation}\left(k, M, V\right)), \forall (n: \mathbb{N}), \operatorname{HasIndSummand}\left(rho, n\right) \Leftrightarrow (let A := \operatorname{tensorPowerRep}\left(rho, n\right), \exists (L: \operatorname{Submodule}\left(k, \operatorname{TensorPower}\left(k, n, V\right)\right)), \exists (C: \operatorname{Submodule}\left(k, \operatorname{TensorPower}\left(k, n, V\right)\right)), \exists (hL: \forall (m: M), L \le Submodule.\operatorname{comap}\left(A\left(m\right), L\right)), (L \ne \perp) \land ((\operatorname{IsCompl}\left(L, C\right)) \land ((\forall (m: M), C \le Submodule.\operatorname{comap}\left(A\left(m\right), C\right)) \land (\exists (W: \operatorname{Representation}\left(k, \operatorname{Units}\left(M\right), L\right)), (Representation.\operatorname{comp}\left(A.\operatorname{subrepresentation}\left(L, hL\right), Units.\operatorname{coeHom}\left(M\right)\right) = W) \land (\forall (m: M), (\neg \operatorname{IsUnit}\left(m\right)) \Rightarrow (A.\operatorname{subrepresentation}\left(L, hL\right)\left(m\right) = 0))))))$$

*Formalization.* `D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.HasIndSummand` (`✓ std3`).

*Citation.* David He and Daniel Tubbenhauer (2025). *Tensor powers of representations of (diagram) monoids*. DOI: [10.48550/arXiv.2508.04054](https://doi.org/10.48550/arXiv.2508.04054). URL: <https://arxiv.org/abs/2508.04054v1>.

*Commentary.*

In arXiv:2508.04054v1, §3A, p. 11 (DOI 10.48550/arXiv.2508.04054), Ind(W) has the action of W on the group of units and zero action on every nonunit. Here A is the diagonal action on TensorPower k n V. The witness hL makes L invariant, IsCompl states that L and C are complementary, and C is invariant as well. W is a representation on L itself and is equal to the restriction of the action on L along Units.coeHom M.

**Definition 1.2 (The natural-degree statement).**

$$claim \Leftrightarrow (\forall (k: Type u), \forall (M: Type v), \forall (V: Type w), [\operatorname{Field}\left(k\right)] [\operatorname{IsAlgClosed}\left(k\right)] [\operatorname{Monoid}\left(M\right)] [\operatorname{Finite}\left(M\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(k, V\right)] [\operatorname{FiniteDimensional}\left(k, V\right)] \forall (rho: \operatorname{Representation}\left(k, M, V\right)), (\forall (m: M), (rho\left(m\right) = 1) \Rightarrow (m = 1)) \Rightarrow (\exists (n: \mathbb{N}), \operatorname{HasIndSummand}\left(rho, n\right)))$$

*Formalization.* `D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.claim` (`✓ std3`).

*Citation.* David He and Daniel Tubbenhauer (2025). *Tensor powers of representations of (diagram) monoids*. DOI: [10.48550/arXiv.2508.04054](https://doi.org/10.48550/arXiv.2508.04054). URL: <https://arxiv.org/abs/2508.04054v1>.

*Commentary.*

Conjecture 3A.2 asks for a summand of the form Ind(W) in some tensor power. The field is algebraically closed of arbitrary characteristic, the monoid is finite, and the representation is finite dimensional and unital. The only action hypothesis is that an element acting as the identity is the monoid identity. The degree ranges over the natural numbers and the summand is required to be nonzero.

**Theorem 1.3 (Existence of the unit-induced summand).**

$$\forall (k: Type u), \forall (M: Type v), \forall (V: Type w), [\operatorname{Field}\left(k\right)] [\operatorname{IsAlgClosed}\left(k\right)] [\operatorname{Monoid}\left(M\right)] [\operatorname{Finite}\left(M\right)] [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(k, V\right)] [\operatorname{FiniteDimensional}\left(k, V\right)] \forall (rho: \operatorname{Representation}\left(k, M, V\right)), (\forall (m: M), (rho\left(m\right) = 1) \Rightarrow (m = 1)) \Rightarrow (\exists (n: \mathbb{N}), \operatorname{HasIndSummand}\left(rho, n\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.result` (`✓ std3`). ∎

*Resolves.* `Problems/he-tubbenhauer-2025-unit-induced-tensor-summand` (proved) by `D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"he-tubbenhauer-2025-unit-induced-tensor-summand","declaration_gid":"D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* David He and Daniel Tubbenhauer (2025). *Tensor powers of representations of (diagram) monoids*. DOI: [10.48550/arXiv.2508.04054](https://doi.org/10.48550/arXiv.2508.04054). URL: <https://arxiv.org/abs/2508.04054v1>.

*Commentary.*

For a nonzero input, every nonunit acts singularly. Kernel and image-annihilator slots give a normalized pure tensor and product covector in the same positive degree. Matrix-coefficient interpolation on the units splits the regular representation in a finite sum of tensor powers. Tensoring with the normalized pair gives a split regular action extended by zero. Compressing the resulting projection to a single component yields an equivariant endomorphism with a nonzero eigenvalue. The stable range and kernel give the requested invariant decomposition in that positive degree. For the zero representation, the identity hypothesis forces the monoid to be trivial. Degree zero is the coefficient field and supplies the summand, while every positive tensor power is zero.

The monoid counting application, equation (3A.1) of the paper, remains unformalized here. The existing TensorNullSummand.result treats Conjecture 4.2 for singular nonunital semigroup representations, including their separate indecomposable-summand ratio limit.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.HasIndSummand`
- Truth anchor: `D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.claim`
- Truth anchor: `D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.result`
- Dependency: [D5/S3/HomologicalAlgebra/TensorNullSummand](TensorNullSummand.md)

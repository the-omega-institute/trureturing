# Positively weighted exact complex projective qubit designs

## Abstract

Extract the fourth tensor equation and the single-copy POVM from exact qubit designs.

**Definition 1.1 (Exactness at every order up to the design strength).**

$$\forall (\iota: Type) [\operatorname{Fintype}\left(\iota\right)], \forall (t: \mathbb{N}), \forall (w: \iota \to \mathbb{R}), \forall (psi: \iota \to \left(\operatorname{Fin}\left(2\right) \to \mathbb{C}\right)), \operatorname{ExactQubitDesign}\left(t, w, psi\right) \Leftrightarrow \left((\forall (i: \iota), 0 < \operatorname{w}\left(i\right)) \land ((\sum_{i: \iota} \operatorname{w}\left(i\right) = 1) \land ((\forall (i: \iota), \operatorname{dotProduct}\left(\operatorname{star}\left(\operatorname{psi}\left(i\right)\right), \operatorname{psi}\left(i\right)\right) = 1) \land (\forall (n: \mathbb{N}), 1 \le n \Rightarrow \left(n \le t \Rightarrow \sum_{i: \iota} \operatorname{smul}\left((\operatorname{w}\left(i\right): \mathbb{C}), \operatorname{tensorPower}\left(n, \operatorname{density}\left(\operatorname{psi}\left(i\right)\right)\right)\right) = \operatorname{smul}\left(\frac{1}{n + 1}, \operatorname{symmetricProjector}\left(n\right)\right)\right))))\right)$$

*Formalization.* `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Design.ExactQubitDesign` (`✓ std3`).

*Citation.* Zhiyao Yang, Bowen Xiao and Huangjun Zhu (2026). *Sharp Uniform Fisher Information Bounds from Projective Designs*. DOI: [10.48550/arXiv.2611.17288](https://doi.org/10.48550/arXiv.2611.17288). URL: <https://arxiv.org/abs/2611.17288v1>.

*Commentary.*

Section II.2 and Eq. (2) require a finite family of strictly positive design weights of sum one and unit complex kets. The moment is required for every positive order through t. The normalized symmetric projector has denominator n plus one at order n in dimension two. The first moment normalizes the single-copy effects. The fourth moment, when available, is transported to the basis of four qubit factors.

**Theorem 1.2 (The fourth moment in the tuple basis).**

$$\forall (\iota: Type) [\operatorname{Fintype}\left(\iota\right)], \forall (t: \mathbb{N}), \forall (w: \iota \to \mathbb{R}), \forall (psi: \iota \to \left(\operatorname{Fin}\left(2\right) \to \mathbb{C}\right)), 4 \le t \Rightarrow \left(\operatorname{ExactQubitDesign}\left(t, w, psi\right) \Rightarrow \sum_{i: \iota} \operatorname{smul}\left(\operatorname{ofReal}\left(\operatorname{w}\left(i\right)\right), \operatorname{fourTensor}\left(\operatorname{density}\left(\operatorname{psi}\left(i\right)\right), \operatorname{density}\left(\operatorname{psi}\left(i\right)\right), \operatorname{density}\left(\operatorname{psi}\left(i\right)\right), \operatorname{density}\left(\operatorname{psi}\left(i\right)\right)\right)\right) = \operatorname{smul}\left(\frac{1}{5}, \operatorname{symmetricProjector4}\left(\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Design.design_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zhiyao Yang, Bowen Xiao and Huangjun Zhu (2026). *Sharp Uniform Fisher Information Bounds from Projective Designs*. DOI: [10.48550/arXiv.2611.17288](https://doi.org/10.48550/arXiv.2611.17288). URL: <https://arxiv.org/abs/2611.17288v1>.

*Commentary.*

Select the order-four equation and evaluate each matrix entry at the corresponding four-letter words. The tensor products agree entrywise, and the permutation averages agree under the same index change.

**Theorem 1.3 (The single-copy effects sum to the identity).**

$$\forall (\iota: Type) [\operatorname{Fintype}\left(\iota\right)], \forall (t: \mathbb{N}), \forall (w: \iota \to \mathbb{R}), \forall (psi: \iota \to \left(\operatorname{Fin}\left(2\right) \to \mathbb{C}\right)), 1 \le t \Rightarrow \left(\operatorname{ExactQubitDesign}\left(t, w, psi\right) \Rightarrow \sum_{i: \iota} \operatorname{effect}\left(\operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right) = 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Design.design_effects_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zhiyao Yang, Bowen Xiao and Huangjun Zhu (2026). *Sharp Uniform Fisher Information Bounds from Projective Designs*. DOI: [10.48550/arXiv.2611.17288](https://doi.org/10.48550/arXiv.2611.17288). URL: <https://arxiv.org/abs/2611.17288v1>.

*Commentary.*

At order one, every permutation fixes each word. The right side of the moment equation is therefore half the identity. Multiplying by two gives the sum of the single-copy effects.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Design.ExactQubitDesign`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Design.design_effects_sum`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Design.design_four`
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Projector](Projector.md)
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Pure](Pure.md)

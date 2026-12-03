# Hellinger separation for exact qubit designs

## Abstract

Improve the higher-order Hellinger guarantee for positively weighted exact qubit designs.

**Definition 1.1 (Exactness at every order up to the design strength).**

$$\forall (\iota: Type) [\operatorname{Fintype}\left(\iota\right)], \forall (t: \mathbb{N}), \forall (w: \iota \to \mathbb{R}), \forall (psi: \iota \to \left(\operatorname{Fin}\left(2\right) \to \mathbb{C}\right)), \operatorname{ExactQubitDesign}\left(t, w, psi\right) \Leftrightarrow \left((\forall (i: \iota), 0 < \operatorname{w}\left(i\right)) \land ((\sum_{i: \iota} \operatorname{w}\left(i\right) = 1) \land ((\forall (i: \iota), \operatorname{dotProduct}\left(\operatorname{star}\left(\operatorname{psi}\left(i\right)\right), \operatorname{psi}\left(i\right)\right) = 1) \land (\forall (n: \mathbb{N}), 1 \le n \Rightarrow \left(n \le t \Rightarrow \sum_{i: \iota} \operatorname{smul}\left((\operatorname{w}\left(i\right): \mathbb{C}), \operatorname{tensorPower}\left(n, \operatorname{rankOneDensity}\left(\operatorname{psi}\left(i\right)\right)\right)\right) = \operatorname{smul}\left(\frac{1}{n + 1}, \operatorname{symmetricProjector}\left(n\right)\right)\right))))\right)$$

*Formalization.* `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.ExactQubitDesign` (`✓ std3`).

*Citation.* Zhiyao Yang, Bowen Xiao and Huangjun Zhu (2026). *Sharp Uniform Fisher Information Bounds from Projective Designs*. DOI: [10.48550/arXiv.2611.17288](https://doi.org/10.48550/arXiv.2611.17288). URL: <https://arxiv.org/abs/2611.17288v1>.

*Commentary.*

Section II.2 and Eq. (2) require a finite family of strictly positive design weights of sum one and unit complex kets. The moment is required for every positive order through t. The normalized symmetric projector has denominator n plus one at order n in dimension two. The first moment normalizes the single-copy effects. The fourth moment, when available, is transported to the basis of four qubit factors.

**Theorem 1.2 (The single-copy effects sum to the identity).**

$$\forall (\iota: Type) [\operatorname{Fintype}\left(\iota\right)], \forall (t: \mathbb{N}), \forall (w: \iota \to \mathbb{R}), \forall (psi: \iota \to \left(\operatorname{Fin}\left(2\right) \to \mathbb{C}\right)), 1 \le t \Rightarrow \left(\operatorname{ExactQubitDesign}\left(t, w, psi\right) \Rightarrow \sum_{i: \iota} \operatorname{effect}\left(\operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right) = 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.design_effects_sum` (`✓ std3`). ∎

*Citation.* Zhiyao Yang, Bowen Xiao and Huangjun Zhu (2026). *Sharp Uniform Fisher Information Bounds from Projective Designs*. DOI: [10.48550/arXiv.2611.17288](https://doi.org/10.48550/arXiv.2611.17288). URL: <https://arxiv.org/abs/2611.17288v1>.

*Commentary.*

Section II.2 states the identity for the associated effects. At order one every permutation fixes each word, so the right side of the design moment is half the identity. Multiplying by two gives the sum of the single-copy effects.

**Theorem 1.3 (Fourth-order exactness yields both Hellinger bounds).**

$$\forall (\iota: Type) [\operatorname{Fintype}\left(\iota\right)], \forall (t: \mathbb{N}), 4 \le t \Rightarrow \forall (w: \iota \to \mathbb{R}), \forall (psi: \iota \to \left(\operatorname{Fin}\left(2\right) \to \mathbb{C}\right)), \operatorname{ExactQubitDesign}\left(t, w, psi\right) \Rightarrow \forall (x: \operatorname{Fin}\left(2\right) \to \mathbb{C}), \forall (y: \operatorname{Fin}\left(2\right) \to \mathbb{C}), \operatorname{dotProduct}\left(\operatorname{star}\left(x\right), x\right) = 1 \Rightarrow \left(\operatorname{dotProduct}\left(\operatorname{star}\left(y\right), y\right) = 1 \Rightarrow \left(\frac{163}{480} \cdot \operatorname{infidelity}\left(x, y\right) \le \operatorname{hellingerSq}\left((\Lambda (i: \iota), \operatorname{born}\left(x, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right)), (\Lambda (i: \iota), \operatorname{born}\left(y, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right))\right) \land \frac{\operatorname{infidelity}\left(x, y\right) \cdot \left(176 - 13 \cdot \operatorname{infidelity}\left(x, y\right)\right)}{480} \le \operatorname{hellingerSq}\left((\Lambda (i: \iota), \operatorname{born}\left(x, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right)), (\Lambda (i: \iota), \operatorname{born}\left(y, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.qubit_design_hellinger` (`✓ std3`). ∎

*Resolves.* `Problems/yang-xiao-zhu-2026-qubit-hellinger` (proved) by `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.qubit_design_hellinger`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"yang-xiao-zhu-2026-qubit-hellinger","declaration_gid":"D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.qubit_design_hellinger","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zhiyao Yang, Bowen Xiao and Huangjun Zhu (2026). *Sharp Uniform Fisher Information Bounds from Projective Designs*. DOI: [10.48550/arXiv.2611.17288](https://doi.org/10.48550/arXiv.2611.17288). URL: <https://arxiv.org/abs/2611.17288v1>.

*Commentary.*

The effects are twice the positive design weights times the unit-ket projectors. The Born masses use these effects on a single copy. The distance is the sum of squared square-root differences in Eq. (50), and infidelity is one minus the real trace overlap of the pure-state density matrices. Zero Born masses are permitted by the square-root estimate. The fourth-moment contraction uses identities in unused factors. Write B and v for the real trace pairings of each design projector with the difference and the centered sum of the two densities. The design-weighted moments of B squared, B squared times v, B squared times v squared, and B to the fourth power are respectively infidelity over three, zero, infidelity times one minus infidelity over fifteen, and infidelity squared over five. The weighted pointwise estimate gives the polynomial bound. Its difference from the linear bound is thirteen times infidelity times one minus infidelity, divided by 480. Orthogonal kets have infidelity one, giving a squared distance of at least 163/480.

**Theorem 1.4 (Coincident density matrices give zero distance and infidelity).**

$$\forall (\iota: Type) [\operatorname{Fintype}\left(\iota\right)], \forall (w: \iota \to \mathbb{R}), \forall (psi: \iota \to \left(\operatorname{Fin}\left(2\right) \to \mathbb{C}\right)), \forall (x: \operatorname{Fin}\left(2\right) \to \mathbb{C}), \forall (y: \operatorname{Fin}\left(2\right) \to \mathbb{C}), \operatorname{dotProduct}\left(\operatorname{star}\left(x\right), x\right) = 1 \Rightarrow \left(\operatorname{rankOneDensity}\left(x\right) = \operatorname{rankOneDensity}\left(y\right) \Rightarrow \left(\operatorname{infidelity}\left(x, y\right) = 0 \land \operatorname{hellingerSq}\left((\Lambda (i: \iota), \operatorname{born}\left(x, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right)), (\Lambda (i: \iota), \operatorname{born}\left(y, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right))\right) = 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.equal_state_case` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zhiyao Yang, Bowen Xiao and Huangjun Zhu (2026). *Sharp Uniform Fisher Information Bounds from Projective Designs*. DOI: [10.48550/arXiv.2611.17288](https://doi.org/10.48550/arXiv.2611.17288). URL: <https://arxiv.org/abs/2611.17288v1>.

*Commentary.*

Equal densities give equal Born masses outcome by outcome. The square-root differences are all zero. The common unit-state density is idempotent of trace one, so infidelity is zero.

**Theorem 1.5 (The qubit coefficient in Proposition 13 can be increased).**

$$\forall (\iota: Type) [\operatorname{Fintype}\left(\iota\right)], \forall (k: \mathbb{N}), \forall (t: \mathbb{N}), 3 \le k \Rightarrow \left(2 \cdot k - 1 \le t \Rightarrow \forall (w: \iota \to \mathbb{R}), \forall (psi: \iota \to \left(\operatorname{Fin}\left(2\right) \to \mathbb{C}\right)), \operatorname{ExactQubitDesign}\left(t, w, psi\right) \Rightarrow \forall (x: \operatorname{Fin}\left(2\right) \to \mathbb{C}), \forall (y: \operatorname{Fin}\left(2\right) \to \mathbb{C}), \operatorname{dotProduct}\left(\operatorname{star}\left(x\right), x\right) = 1 \Rightarrow \left(\operatorname{dotProduct}\left(\operatorname{star}\left(y\right), y\right) = 1 \Rightarrow \left(\left(\frac{1}{3} + \frac{1}{160}\right) \cdot \operatorname{infidelity}\left(x, y\right) \le \operatorname{hellingerSq}\left((\Lambda (i: \iota), \operatorname{born}\left(x, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right)), (\Lambda (i: \iota), \operatorname{born}\left(y, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right))\right) \land \left(\sum_{i: \iota} \operatorname{born}\left(x, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right) = 1 \land \sum_{i: \iota} \operatorname{born}\left(y, \operatorname{w}\left(i\right), \operatorname{psi}\left(i\right)\right) = 1\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.higher_order_guarantee` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zhiyao Yang, Bowen Xiao and Huangjun Zhu (2026). *Sharp Uniform Fisher Information Bounds from Projective Designs*. DOI: [10.48550/arXiv.2611.17288](https://doi.org/10.48550/arXiv.2611.17288). URL: <https://arxiv.org/abs/2611.17288v1>.

*Commentary.*

At dimension two, the rising factorial (d minus two) with index k minus one in Eq. (64) vanishes for k at least three. The source coefficient is one third. The order conditions imply t is at least four, so the same design and the same single-copy measurement admit a uniform coefficient larger by 1/160. The first design moment makes each of the two Born mass functions sum to one.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.ExactQubitDesign`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.design_effects_sum`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.equal_state_case`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.higher_order_guarantee`
- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/QubitHellinger.qubit_design_hellinger`
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Moments](Moments.md)
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Scalar](Scalar.md)

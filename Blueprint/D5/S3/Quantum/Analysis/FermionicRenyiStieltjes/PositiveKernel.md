# A positive logarithmic representation of fermionic Renyi entropy

## Abstract

An explicit positive logarithmic mixture for single-mode fermionic Renyi entropy at every order strictly between zero and one.

This scalar theorem supplies the kernel needed by the fermionic Gaussian conjecture in Request #1410. It does not assert the matrix strong-subadditivity theorem, the balanced-transfer theorem, or the endpoint orders zero and one. The entropy convention is the single-mode power sum in Section IV.2 of Camilo, Landi and Eliëns. The positive representation below is derived from the repository's bosonic representation; historical priority is not asserted.

**Definition 1.1 (The single-mode entropy).**

$$\forall (\alpha: \mathbb{R}), (\forall (\lambda: \mathbb{R}), ((\operatorname{renyiFunction}\left(\alpha, \lambda\right): \mathbb{R}) = \frac{\operatorname{Real.log}\left(((\frac{(1) + (\lambda)}{2})^{\alpha}) + ((\frac{(1) - (\lambda)}{2})^{\alpha})\right)}{(1) - (\alpha)}))$$

*Formalization.* `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.renyiFunction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

The physical covariance eigenvalue lies between minus one and one. The two occupation probabilities are (1+λ)/2 and (1−λ)/2. The definition uses their power sum and is even in λ.

**Definition 1.2 (The explicit logarithmic density).**

$$\forall (\alpha: \mathbb{R}), (\forall (x: \mathbb{R}), ((\operatorname{renyiWeight}\left(\alpha, x\right): \mathbb{R}) = \frac{(((2) \cdot (\alpha)) \cdot (\operatorname{Real.sin}\left((\operatorname{Real.pi}) \cdot (\alpha)\right))) \cdot (((1) - ((x)^{2}))^{(\alpha) - (1)})}{((\operatorname{Real.pi}) \cdot ((1) - (\alpha))) \cdot (((((1) + (x))^{(2) \cdot (\alpha)}) + (((1) - (x))^{(2) \cdot (\alpha)})) + (((2) \cdot (((1) - ((x)^{2}))^{\alpha})) \cdot (\operatorname{Real.cos}\left((\operatorname{Real.pi}) \cdot (\alpha)\right))))}))$$

*Formalization.* `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.renyiWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

The plus sign before the cosine term distinguishes this density from the bosonic density. Its normalization includes the factor 1/(1−α).

**Theorem 1.3 (Strict positivity).**

$$\forall (\alpha: \mathbb{R}), (\forall (x: \mathbb{R}), ((0 < \alpha) \Rightarrow ((\alpha < 1) \Rightarrow ((0 \le x) \Rightarrow ((x < 1) \Rightarrow (0 < \operatorname{renyiWeight}\left(\alpha, x\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.weight_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

Put a=(1+x)^α and b=(1−x)^α. The final denominator factor is (a+b cos(πα))²+b² sin²(πα). The second summand is positive when 0≤x<1 and 0<α<1.

**Theorem 1.4 (Integrability).**

$$\forall (\alpha: \mathbb{R}), ((0 < \alpha) \Rightarrow ((\alpha < 1) \Rightarrow (\operatorname{MeasureTheory.IntegrableOn}\left(\operatorname{renyiWeight}\left(\alpha\right), \operatorname{Set.Ioo}\left((0: \mathbb{R}), 1\right), \operatorname{MeasureTheory.volume}\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.weight_integrable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

Multiply the bosonic density of order β by β−1. At β=1 this scaled density is zero. The difference of the scaled densities at 2α and α, divided by 1−α, equals the explicit fermionic density. The bosonic integrability theorem therefore applies without excluding α=1/2.

**Theorem 1.5 (The exact mass).**

$$\forall (\alpha: \mathbb{R}), ((0 < \alpha) \Rightarrow ((\alpha < 1) \Rightarrow (\int_{(x: \mathbb{R}) \in \operatorname{Set.Ioo}\left((0: \mathbb{R}), 1\right)} (\operatorname{renyiWeight}\left(\alpha, x\right))\,dx = \frac{\alpha}{(2) \cdot ((1) - (\alpha))})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.weight_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

The scaled bosonic mass is (β−1)/2, including its zero value at β=1. Subtracting the masses at 2α and α and dividing by 1−α gives α/(2(1−α)).

**Theorem 1.6 (The scalar entropy representation).**

$$\forall (\alpha: \mathbb{R}), (\forall (\lambda: \mathbb{R}), ((0 < \alpha) \Rightarrow ((\alpha < 1) \Rightarrow ((\operatorname{abs}\left(\lambda\right) \le 1) \Rightarrow ((\operatorname{MeasureTheory.IntegrableOn}\left(\lambda (x: \mathbb{R}) \mapsto ((\operatorname{renyiWeight}\left(\alpha, x\right)) \cdot (\operatorname{Real.log}\left((1) - (((\lambda)^{2}) \cdot ((x)^{2}))\right))), \operatorname{Set.Ioo}\left((0: \mathbb{R}), 1\right), \operatorname{MeasureTheory.volume}\right)) \land (\operatorname{renyiFunction}\left(\alpha, \lambda\right) = (\operatorname{Real.log}\left(2\right)) + (\int_{(x: \mathbb{R}) \in \operatorname{Set.Ioo}\left((0: \mathbb{R}), 1\right)} ((\operatorname{renyiWeight}\left(\alpha, x\right)) \cdot (\operatorname{Real.log}\left((1) - (((\lambda)^{2}) \cdot ((x)^{2}))\right)))\,dx)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.stieltjes_representation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

For 0<λ≤1 set ν=1/λ, A=(ν+1)/2 and B=(ν−1)/2. The identity A^(2α)−B^(2α)=(A^α−B^α)(A^α+B^α) subtracts the two scaled bosonic logarithmic representations. The density identity follows from the corresponding difference of squares in the Poisson denominators and the double-angle identities. The constants reduce to log 2. Replacing log(ν²−x²) by log(1−λ²x²)−2 log λ shifts the integral by its exact mass and cancels the entropy's logarithmic scale term. The existing bosonic theorem at ν=1 supplies integrability for pure modes. At α=1/2 the order-one scaled identity is identically zero, so no excluded bosonic representation is invoked. At λ=0 the integrand vanishes and the entropy is log 2. Evenness gives negative λ.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.renyiFunction`
- Truth anchor: `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.renyiWeight`
- Truth anchor: `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.stieltjes_representation`
- Truth anchor: `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.weight_integrable`
- Truth anchor: `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.weight_mass`
- Truth anchor: `D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel.weight_pos`
- Dependency: [D5/S3/Quantum/Analysis/BosonicRenyiStieltjes](../BosonicRenyiStieltjes.md)

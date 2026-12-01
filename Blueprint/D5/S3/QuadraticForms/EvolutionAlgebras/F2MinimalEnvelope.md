# Unique minimal evolution envelopes in dimension two over the two-element field

## Abstract

Every two-dimensional commutative bilinear algebra over the two-element field has a minimum evolution envelope, unique up to an isomorphism over the source.

**Definition 1.1 (Evolution envelope).**

$$\forall A \in \operatorname{Type}_{u},\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, A\right)] \forall E \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, E\right)] \forall mu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, A\right),\; \forall nu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, E\right),\; \forall f \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, E\right),\; \operatorname{IsEnvelope}\left(mu, nu, f\right) \Leftrightarrow (\operatorname{Evol}\left(nu\right) \land \left(\operatorname{Inj}\left(f\right) \land \left((\forall x \in A,\; \forall y \in A,\; f\left(mu\left(x, y\right)\right) = nu\left(f\left(x\right), f\left(y\right)\right)) \land \operatorname{Sq}\left(nu\right) \subseteq \operatorname{Range}\left(f\right)\right)\right))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.IsEnvelope` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Commentary.*

A natural basis is a Hamel basis on which distinct basis vectors multiply to zero. The commutative target has such a basis, and the product-span inclusion is the condition in Costoya, Fernández Ouaridi and Viruel's Definition 3.1.

**Definition 1.2 (Minimum envelope).**

$$\forall A \in \operatorname{Type}_{u},\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, A\right)] \forall E \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, E\right)] [\operatorname{FinDim}\left(\mathbb{F}_{2}, E\right)] \forall mu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, A\right),\; \forall nu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, E\right),\; \forall f \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, E\right),\; \left(\operatorname{IsMinimalEnvelope}_{z}\right)\left(mu, nu, f\right) \Leftrightarrow (\operatorname{IsEnvelope}\left(mu, nu, f\right) \land (\forall H \in \operatorname{Type}_{z},\; [\operatorname{AddCommGroup}\left(H\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, H\right)] [\operatorname{FinDim}\left(\mathbb{F}_{2}, H\right)] \forall xi \in \operatorname{Bilin}\left(\mathbb{F}_{2}, H\right),\; \forall g \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, H\right),\; (\operatorname{IsEnvelope}\left(mu, xi, g\right)) \Rightarrow \operatorname{dim}\left(E\right) \le \operatorname{dim}\left(H\right)))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.IsMinimalEnvelope` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Commentary.*

The dimension comparison ranges over arbitrary finite-dimensional envelope carriers. Taking coordinates in a basis gives an equivalent minimum over coordinate spaces.

**Definition 1.3 (Equivalence over the source).**

$$\forall A \in \operatorname{Type}_{u},\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, A\right)] \forall E \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, E\right)] \forall G \in \operatorname{Type}_{w},\; [\operatorname{AddCommGroup}\left(G\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, G\right)] \forall nu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, E\right),\; \forall xi \in \operatorname{Bilin}\left(\mathbb{F}_{2}, G\right),\; \forall f \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, E\right),\; \forall g \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, G\right),\; \operatorname{EquivalentOver}\left(nu, xi, f, g\right) \Leftrightarrow (\exists e \in \operatorname{LinEquiv}\left(\mathbb{F}_{2}, E, G\right),\; (\forall x \in E,\; \forall y \in E,\; e\left(nu\left(x, y\right)\right) = xi\left(e\left(x\right), e\left(y\right)\right)) \land (\forall x \in A,\; e\left(f\left(x\right)\right) = g\left(x\right)))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.EquivalentOver` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Commentary.*

The linear equivalence preserves the target products and intertwines the two specified source embeddings.

**Theorem 1.4 (Existence and uniqueness over the source).**

$$\forall A \in \operatorname{Type}_{u},\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, A\right)] \forall mu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, A\right),\; (\operatorname{dim}\left(A\right) = 2) \Rightarrow \left((\forall x \in A,\; \forall y \in A,\; mu\left(x, y\right) = mu\left(y, x\right)) \Rightarrow \left((\exists n \in \mathbb{N},\; \exists nu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, \operatorname{Fin}\left(n\right) \to \mathbb{F}_{2}\right),\; \exists f \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, \operatorname{Fin}\left(n\right) \to \mathbb{F}_{2}\right),\; \left(\operatorname{IsMinimalEnvelope}_{z}\right)\left(mu, nu, f\right)) \land (\forall E \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, E\right)] [\operatorname{FinDim}\left(\mathbb{F}_{2}, E\right)] \forall G \in \operatorname{Type}_{w},\; [\operatorname{AddCommGroup}\left(G\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, G\right)] [\operatorname{FinDim}\left(\mathbb{F}_{2}, G\right)] \forall nu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, E\right),\; \forall xi \in \operatorname{Bilin}\left(\mathbb{F}_{2}, G\right),\; \forall f \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, E\right),\; \forall g \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, G\right),\; (\left(\operatorname{IsMinimalEnvelope}_{z}\right)\left(mu, nu, f\right)) \Rightarrow \left((\left(\operatorname{IsMinimalEnvelope}_{z}\right)\left(mu, xi, g\right)) \Rightarrow \operatorname{EquivalentOver}\left(nu, xi, f, g\right)\right))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.result` (`✓ std3`). ∎

*Resolves.* `Problems/cfv-2026-minimal-evolution-envelope-f2` (proved) by `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cfv-2026-minimal-evolution-envelope-f2","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Theorems 2.1 and 3.5 of Costoya, Fernández Ouaridi and Viruel give the dimension bound. In a source basis, the three-coordinate construction appends the sum of the two coordinates. The mixed source product gives the third diagonal weight. Subtracting it from each source square before embedding gives the other two weights. The target product span lies in the image, and the first two coordinates recover the input.

In minimum dimension two the embeddings are themselves isomorphisms. In minimum dimension three, having only two distinct nonzero coordinate restrictions would give a source natural basis. The three restrictions are therefore all the nonzero forms. Match them in order and evaluate the two source squares and the mixed product to recover the three target weights.

This settles Question 5.8 and the uniqueness clause of survey Question 42 for two-dimensional algebras over the two-element field. Remark 5.7 of the original article gives nonisomorphic minimum envelopes for the complex dual numbers.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.EquivalentOver`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.IsEnvelope`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.IsMinimalEnvelope`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.result`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction](DerivationAnnihilatorObstruction.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionEnvelopeBound](EvolutionEnvelopeBound.md)

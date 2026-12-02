# Five-dimensional evolution envelopes for ternary products

## Abstract

Every commutative ternary product over a field with two nonzero and at least four elements has a five-dimensional evolution envelope.

**Theorem 1.1 (The five-dimensional upper bound).**

$$\forall K \in Field,\; \forall V \in \operatorname{Module}\left(K\right),\; \forall mu \in \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right),\; (\operatorname{Cast}\left(K, 2\right) \ne 0 \land \left(4 \le \operatorname{Cardinal}\left(K\right) \land \left(\operatorname{finrank}\left(K, V\right) = 3 \land (\forall x \in V,\; \forall y \in V,\; mu\left(x, y\right) = mu\left(y, x\right))\right)\right)) \Rightarrow \left(\exists nu \in \operatorname{LinearMap}\left(K, \operatorname{Fin}\left(5\right) \to K, \operatorname{LinearMap}\left(K, \operatorname{Fin}\left(5\right) \to K, \operatorname{Fin}\left(5\right) \to K\right)\right),\; \exists f \in \operatorname{LinearMap}\left(K, V, \operatorname{Fin}\left(5\right) \to K\right),\; \operatorname{finrank}\left(K, \operatorname{Fin}\left(5\right) \to K\right) = 5 \land \left(\operatorname{IsEvolutionAlgebra}\left(nu\right) \land \left((\forall i \in \operatorname{Fin}\left(5\right),\; \forall j \in \operatorname{Fin}\left(5\right),\; i \ne j \Rightarrow nu\left(\operatorname{CoordinateBasis}\left(K, \operatorname{Fin}\left(5\right)\right)\left(i\right), \operatorname{CoordinateBasis}\left(K, \operatorname{Fin}\left(5\right)\right)\left(j\right)\right) = 0) \land \left(\operatorname{Injective}\left(f\right) \land \left((\forall x \in V,\; \forall y \in V,\; f\left(mu\left(x, y\right)\right) = nu\left(f\left(x\right), f\left(y\right)\right)) \land \operatorname{ProductSpan}\left(nu\right) \le \operatorname{Range}\left(f\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope.five_dimensional_envelope` (`✓ std3`). ∎

*Resolves.* `Problems/costoya-fernandez-ouaridi-viruel-2026-ternary-envelope-odd-field` (proved) by `D5/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope.five_dimensional_envelope`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"costoya-fernandez-ouaridi-viruel-2026-ternary-envelope-odd-field","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope.five_dimensional_envelope","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Let K be a field in which two is nonzero and whose cardinality is at least four. For every commutative bilinear product mu on a three-dimensional K-vector space V, there is an evolution product nu on the space of five coordinates over K. Its coordinate vectors form a natural basis, so different coordinate vectors multiply to zero. There is an injective K-linear map f preserving every pair product. The linear span of all products for nu lies inside the range of f. The hypotheses allow degenerate products.

The six unordered coefficient slots map to the corresponding source basis products. A kernel of dimension at least three provides independent quadrics on the dual space. A polar determinant furnishes a point where two polar covectors are independent. A linear combination gives a quadric with a smooth isotropic point. After splitting a hyperbolic pair, evaluation at three distinct nonzero scalars shows that every quadric vanishing on its isotropic covectors is proportional to that quadric.

The six-coordinate profiles of the isotropic covectors therefore span the five-dimensional annihilator of the quadric. Choose a basis of five profiles and expand each row of the source multiplication in that basis. The five corresponding covectors still separate source vectors. They give the embedding coordinates. The row expansions determine the five target basis squares inside the image and give multiplicativity by bilinearity.

The field F3 lies outside the cardinality hypothesis. Multiplication of F27 over F3 attains evolution embedding dimension six by the Winograd and de Groote bilinear-rank bound as stated by Ballet, Pieltant, Rambaud and Sijsling in Section 1.2, together with Costoya, Fernández Ouaridi and Viruel, Theorem 3.5. From an evolution embedding, the target natural basis gives a bilinear algorithm with at most one term per coordinate by applying a linear left inverse to the basis squares. This boundary is cited from the literature.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/TernaryOddFieldEnvelope.five_dimensional_envelope`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction](DerivationAnnihilatorObstruction.md)

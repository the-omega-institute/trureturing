# An uncountable rank-one-square obstruction to evolution embeddings

## Abstract

Pointwise finite rank does not suffice for a Hamel evolution envelope in uncountable dimension.

**Definition 1.1 (Binary sequence space).**

$$A = (((\mathbb{N} \to \mathbb{F}_{2}) \times \operatorname{Finsupp}\left(\mathbb{N}, \mathbb{F}_{2}\right)) \times \mathbb{F}_{2})$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope.A` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The product of vector spaces is nested with the first two factors paired together. The first factor contains all binary sequences. Finsupp denotes finitely supported functions.

**Definition 1.2 (Multiplication into the central line).**

$$\forall x \in (\mathbb{N} \to \mathbb{F}_{2}),\; \forall a \in \operatorname{Finsupp}\left(\mathbb{N}, \mathbb{F}_{2}\right),\; \forall s \in \mathbb{F}_{2},\; \forall y \in (\mathbb{N} \to \mathbb{F}_{2}),\; \forall b \in \operatorname{Finsupp}\left(\mathbb{N}, \mathbb{F}_{2}\right),\; \forall t \in \mathbb{F}_{2},\; mu\left(((x, a), s), ((y, b), t)\right) = ((0, 0), \operatorname{Pair}\left(a, y\right) + \operatorname{Pair}\left(b, x\right))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope.multiplication` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The central line is the last scalar factor. Pair(a,y) sums a(n)y(n) over the finite support of a. The multiplication adds this pairing to its transpose. This is the one-dimensional-square construction of Dolores Martín Barquero, Cándido Martín González and Juana Sánchez-Ortega, Theorem 3.2 of Commutative Algebras with One-Dimensional Square (doi:10.1007/s00009-025-02812-7).

**Theorem 1.3 (No Hamel natural-basis envelope).**

$$(\forall x \in A,\; \forall y \in A,\; mu\left(x, y\right) = mu\left(y, x\right)) \land \left((\forall x \in A,\; \forall y \in A,\; \forall z \in A,\; mu\left(mu\left(x, y\right), z\right) = mu\left(x, mu\left(y, z\right)\right)) \land \left(\operatorname{aleph}_{0} < \operatorname{Rank}\left(\mathbb{F}_{2}, A\right) \land \left(\operatorname{Rank}\left(\mathbb{F}_{2}, \operatorname{Sq}\left(mu\right)\right) = 1 \land \left(\operatorname{Cube}\left(mu\right) = \perp \land \left((\forall x \in A,\; \operatorname{Rank}\left(\mathbb{F}_{2}, \operatorname{Range}\left(mu\left(x\right)\right)\right) \le 1) \land (\forall E \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(E\right)] [\operatorname{Module}\left(\mathbb{F}_{2}, E\right)] \forall nu \in \operatorname{Bilin}\left(\mathbb{F}_{2}, E\right),\; (\exists I \in \operatorname{Type}_{w},\; \exists b \in \operatorname{Basis}\left(I, \mathbb{F}_{2}, E\right),\; \forall i \in I,\; \forall j \in I,\; (i \ne j) \Rightarrow nu\left(b\left(i\right), b\left(j\right)\right) = 0) \Rightarrow \neg (\exists f \in \operatorname{Lin}\left(\mathbb{F}_{2}, A, E\right),\; \operatorname{Inj}\left(f\right) \land (\forall x \in A,\; \forall y \in A,\; f\left(mu\left(x, y\right)\right) = nu\left(f\left(x\right), f\left(y\right)\right))))\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope.registered_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Commentary.*

Rank means Hamel dimension over the binary field. Sq is the span of all products and Cube is the span of all left-associated triple products. Every product lies on the central line, which annihilates the algebra. This gives associativity, the zero cube and the pointwise rank bound. Pairing a coordinate tester with the all-ones sequence gives a generator of the line. The source has uncountable Hamel rank, since a countable Hamel basis over the binary field would give a countable finitely supported coordinate space.

Suppose f is an injective multiplicative linear map. Take the countable union of the finite supports of the images of the testers (0, δₙ, 0). For a source sequence x, restrict the Hamel coordinates of f(x, 0, 0) to that union. Equal restrictions give equal products with each tester image, since mixed basis products vanish. Multiplicativity and injectivity then recover every bit of x. This injects all binary sequences into a countable space of finitely supported binary functions, contrary to Cantor's diagonal argument.

Bilin(K,E) and Lin(K,A,E) are spaces of bilinear products and linear maps. The target carrier and Hamel basis index have independent universes v and w, with no bound on the basis cardinality. The countable Hamel basis criterion gives a positive answer to Costoya, Fernández Ouaridi and Viruel's Question 2.3 in countable dimension. This example shows that the finite-rank converse fails in unrestricted dimension even over the binary field.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope.A`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope.multiplication`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/UncountableRankOneEnvelope.registered_obstruction`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope](CountableEvolutionEnvelope.md)

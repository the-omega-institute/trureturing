# The finite-rank criterion for countable evolution envelopes

## Abstract

For commutative bilinear products with a countable Hamel basis, embeddability in an algebraic evolution algebra is equivalent to finite rank of every left multiplication.

**Theorem 1.1 (Finite-rank necessity in arbitrary dimension).**

$$\forall K \in \operatorname{Type}_{u},\; [\operatorname{Field}\left(K\right)] \forall A \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Module}\left(K, A\right)] \forall V \in \operatorname{Type}_{w},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall J \in \operatorname{Type}_{z},\; \forall b \in \operatorname{Basis}\left(J, K, V\right),\; \forall mu \in \operatorname{Bilin}\left(K, A\right),\; \forall nu \in \operatorname{Bilin}\left(K, V\right),\; (\forall i \in J,\; \forall j \in J,\; (i \ne j) \Rightarrow nu\left(b\left(i\right), b\left(j\right)\right) = 0) \Rightarrow \left(\forall f \in \operatorname{Lin}\left(K, A, V\right),\; (\operatorname{Inj}\left(f\right)) \Rightarrow \left((\forall x \in A,\; \forall y \in A,\; f\left(mu\left(x, y\right)\right) = nu\left(f\left(x\right), f\left(y\right)\right)) \Rightarrow \left(\forall x \in A,\; \operatorname{FinDim}\left(K, \operatorname{Range}\left(mu\left(x\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.finiteRank_of_natural_basis_embedding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Commentary.*

Let K be any field. The two vector spaces and the target basis index have independent universes. Bilin and Lin denote the spaces of bilinear and linear maps over K, respectively. The distinct vectors of the Hamel basis b of V have zero product. Multiplication by f(x) ranges in the span of the basis squares at the finite support of f(x). The multiplicative injection f restricts to an injection of the corresponding left-multiplication ranges.

This is the finite-support obstruction used in Remark 2.2 by Costoya, Fernández Ouaridi and Viruel. In their polynomial example, multiplication by the unit has infinite-dimensional range.

**Theorem 1.2 (A countable envelope with the same product span).**

$$\forall K \in \operatorname{Type}_{u},\; [\operatorname{Field}\left(K\right)] \forall A \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Module}\left(K, A\right)] \forall I \in \operatorname{Type}_{w},\; [\operatorname{Countable}\left(I\right)] \forall b \in \operatorname{Basis}\left(I, K, A\right),\; \forall mu \in \operatorname{Bilin}\left(K, A\right),\; (\forall x \in A,\; \forall y \in A,\; mu\left(x, y\right) = mu\left(y, x\right)) \Rightarrow \left((\forall x \in A,\; \operatorname{FinDim}\left(K, \operatorname{Range}\left(mu\left(x\right)\right)\right)) \Rightarrow \left(\exists J \in \operatorname{Type},\; [\operatorname{Countable}\left(J\right)] \exists nu \in \operatorname{Bilin}\left(K, \operatorname{Finsupp}\left(J, K\right)\right),\; \exists f \in \operatorname{Lin}\left(K, A, \operatorname{Finsupp}\left(J, K\right)\right),\; \operatorname{Evol}\left(nu\right) \land \left(\operatorname{Inj}\left(f\right) \land \left((\forall x \in A,\; \forall y \in A,\; f\left(mu\left(x, y\right)\right) = nu\left(f\left(x\right), f\left(y\right)\right)) \land \left(\operatorname{Sq}\left(nu\right) = \operatorname{Map}\left(f, \operatorname{Sq}\left(mu\right)\right) \land \left(\operatorname{Sq}\left(nu\right) \subseteq \operatorname{Range}\left(f\right) \land ((\neg \operatorname{FinDim}\left(K, A\right)) \Rightarrow \left(\exists e \in \operatorname{Basis}\left(\mathbb{N}, K, \operatorname{Finsupp}\left(J, K\right)\right),\; \forall i \in \mathbb{N},\; \forall j \in \mathbb{N},\; (i \ne j) \Rightarrow nu\left(e\left(i\right), e\left(j\right)\right) = 0\right))\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.exists_countable_full_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Commentary.*

Evol means a commutative bilinear product with a Hamel basis indexed in the lowest universe whose distinct vectors have zero product. Sq is the linear span of all pair products, and Map is the linear image of a subspace. The target carrier is the finitely supported function space on a countable index J. For an infinite-dimensional source, the target has a natural basis indexed by the natural numbers. The inclusion of the target product span in the range of f makes this range an ideal.

Enumerate a spanning sequence, padding with zero as needed. At each stage take a finite supplement to the next common kernel inside the current kernel and add a representative of the next spanning vector. A complement to the overlap with the previous stage gives a finite disjoint block. Their bases form a Hamel basis. Every vector in the original sequence multiplies only finitely many new basis vectors nontrivially, because each sufficiently late block belongs to its kernel. Bilinearity and finite linear combinations give the same property for every source vector.

Extend the pair construction of Costoya, Fernández Ouaridi and Viruel, Theorem 2.1, using one diagonal slot per basis vector and one slot per unordered pair with nonzero mixed product. Each basis vector maps to its own diagonal slot and the finitely many incident pair slots. The diagonal slots recover the source coordinates. A pair slot squares to the image of the mixed product. A diagonal slot squares to the image of the source square after subtracting the incident mixed products. Thus the embedding preserves both diagonal and mixed products. The prescribed squares belong to the image of the source product span, and product preservation gives the reverse inclusion.

**Theorem 1.3 (Algebraic embeddability if and only if finite rank).**

$$\forall K \in \operatorname{Type}_{u},\; [\operatorname{Field}\left(K\right)] \forall A \in \operatorname{Type}_{v},\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Module}\left(K, A\right)] \forall I \in \operatorname{Type}_{w},\; [\operatorname{Countable}\left(I\right)] \forall b \in \operatorname{Basis}\left(I, K, A\right),\; \forall mu \in \operatorname{Bilin}\left(K, A\right),\; (\forall x \in A,\; \forall y \in A,\; mu\left(x, y\right) = mu\left(y, x\right)) \Rightarrow \left((\exists V \in \operatorname{Type}_{u},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \exists nu \in \operatorname{Bilin}\left(K, V\right),\; \exists f \in \operatorname{Lin}\left(K, A, V\right),\; \operatorname{Evol}\left(nu\right) \land \left(\operatorname{Inj}\left(f\right) \land (\forall x \in A,\; \forall y \in A,\; f\left(mu\left(x, y\right)\right) = nu\left(f\left(x\right), f\left(y\right)\right))\right)) \Leftrightarrow (\forall x \in A,\; \operatorname{FinDim}\left(K, \operatorname{Range}\left(mu\left(x\right)\right)\right))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.evolution_embedding_iff_finiteRank` (`✓ std3`). ∎

*Resolves.* `Problems/cfv-2026-countable-evolution-envelope` (proved) by `D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.evolution_embedding_iff_finiteRank`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cfv-2026-countable-evolution-envelope","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.evolution_embedding_iff_finiteRank","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Cristina Costoya; Amir Fernández Ouaridi; Antonio Viruel (2026). *Commutative algebras are ideals of evolution algebras*. DOI: [10.48550/arXiv.2609.32784](https://doi.org/10.48550/arXiv.2609.32784). URL: <https://arxiv.org/abs/2609.32784v1>.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The forward implication uses finite-rank necessity in arbitrary dimension. The reverse implication constructs the countable envelope above. Its carrier can be taken in the field's universe. The countable-basis hypothesis includes finite bases and the empty basis.

This gives a positive extension of the finite embedding theorem in the algebraic setting of Costoya, Fernández Ouaridi and Viruel's Question 2.3 and the third sentence of survey Question 42. Sufficiency here assumes a countable Hamel basis.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.evolution_embedding_iff_finiteRank`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.exists_countable_full_envelope`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope.finiteRank_of_natural_basis_embedding`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/DerivationAnnihilatorObstruction](DerivationAnnihilatorObstruction.md)

# Principal nilness and the natural-basis graph

## Abstract

Principal nilness and ordinary nilpotence for arbitrary Hamel evolution algebras.

**Definition 1.1 (Natural-basis graph).**

$$\forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] \forall V \in \operatorname{Type},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall mu \in \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right),\; \forall I \in \operatorname{Type},\; \forall b \in \operatorname{Basis}\left(I, K, V\right),\; \forall i \in I,\; \forall j \in I,\; \operatorname{edge}\left(mu, b\right)\left(i, j\right) \Leftrightarrow \operatorname{repr}\left(b, mu\left(b\left(i\right), b\left(i\right)\right), j\right) \ne 0$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.edge` (`✓ std3`).

*Citation.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The ordered arrow i to j is present exactly when the j-coordinate of the square of b(i) is nonzero. Loops are permitted.

**Definition 1.2 (Finite directed walk).**

$$\forall I \in \operatorname{Type},\; \forall E \in (I \to (I \to \operatorname{Prop})),\; \forall n \in \mathbb{N},\; \forall a \in I,\; \forall z \in I,\; \operatorname{Walk}\left(E, n, a, z\right) \Leftrightarrow \left(\exists f \in (\mathbb{N} \to I),\; f\left(0\right) = a \land \left(f\left(n\right) = z \land \left(\forall k \in \mathbb{N},\; k < n \Rightarrow E\left(f\left(k\right), f\left(k + 1\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.Walk` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The walk consists of n arrows. Only vertices at positions zero through n enter the relation.

**Definition 1.3 (Acyclicity).**

$$\forall I \in \operatorname{Type},\; \forall E \in (I \to (I \to \operatorname{Prop})),\; \operatorname{Acyclic}\left(E\right) \Leftrightarrow \left(\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(\forall a \in I,\; \neg (\operatorname{Walk}\left(E, n, a, a\right))\right)\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.Acyclic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Every nonempty finite closed directed walk contains a directed cycle. The absence of all such walks includes the exclusion of loops.

**Definition 1.4 (Principal powers).**

$$\forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] \forall V \in \operatorname{Type},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall mu \in \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right),\; \forall x \in V,\; \operatorname{principalIter}\left(mu, x, 0\right) = x \land \left(\forall n \in \mathbb{N},\; \operatorname{principalIter}\left(mu, x, n + 1\right) = mu\left(\operatorname{principalIter}\left(mu, x, n\right), x\right)\right)$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.principalIter` (`✓ std3`).

*Citation.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The index n denotes exponent n+1. Right multiplication by x gives the next principal power, as in the survey's section 1.5.

**Theorem 1.5 (Principal nilness if and only if acyclicity).**

$$\forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] \forall V \in \operatorname{Type},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall mu \in \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right),\; \forall I \in \operatorname{Type},\; \forall b \in \operatorname{Basis}\left(I, K, V\right),\; \left(\forall i \in I,\; \forall j \in I,\; i \ne j \Rightarrow mu\left(b\left(i\right), b\left(j\right)\right) = 0\right) \Rightarrow \left(\left(\forall x \in V,\; \exists n \in \mathbb{N},\; \operatorname{principalIter}\left(mu, x, n\right) = 0\right) \Leftrightarrow \operatorname{Acyclic}\left(\operatorname{edge}\left(mu, b\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.principal_nil_iff_acyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Question 15, first clause. All fields, all Hamel natural bases, and all dimensions are allowed. The coefficient of a product with a fixed element is a sum over that element's finite support. A nonzero principal power yields a walk whose source vertices belong to this support. When the graph has no directed closed walk, these vertices are distinct and eventually exceed the support cardinality. Conversely a shortest nonempty closed walk has only the cycle arrows within its vertex set. For the sum of those basis vertices, every cycle coordinate remains nonzero under successive right multiplications. The shortest-cycle mechanism extends Elduque and Labra's finite-dimensional argument.

**Theorem 1.6 (Uniform principal exponent and directed-walk length).**

$$\forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] \forall V \in \operatorname{Type},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall mu \in \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right),\; \forall I \in \operatorname{Type},\; \forall b \in \operatorname{Basis}\left(I, K, V\right),\; \left(\forall i \in I,\; \forall j \in I,\; i \ne j \Rightarrow mu\left(b\left(i\right), b\left(j\right)\right) = 0\right) \Rightarrow \left(\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(\left(\forall x \in V,\; \operatorname{principalIter}\left(mu, x, n\right) = 0\right) \Leftrightarrow \left(\forall a \in I,\; \forall z \in I,\; \neg (\operatorname{Walk}\left(\operatorname{edge}\left(mu, b\right), n, a, z\right))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.bounded_principal_iff_no_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A common exponent n+1 forces acyclicity. Take the sum of the n source vertices of a hypothetical length-n walk. Acyclicity forbids a backward arrow among these vertices. After r multiplications, the coordinates at positions below r vanish and the coordinate at r is the product of the first r edge coefficients. Its last value is nonzero, over every field. Conversely, a nonzero principal power gives a walk of exactly n arrows.

**Theorem 1.7 (All-bracketing nilpotence bound).**

$$\forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] \forall V \in \operatorname{Type},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall mu \in \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right),\; \forall I \in \operatorname{Type},\; \forall b \in \operatorname{Basis}\left(I, K, V\right),\; \left(\forall i \in I,\; \forall j \in I,\; i \ne j \Rightarrow mu\left(b\left(i\right), b\left(j\right)\right) = 0\right) \Rightarrow \left(\forall N \in \mathbb{N},\; 2 \le N \Rightarrow \left(\left(\forall x \in V,\; \operatorname{principalIter}\left(mu, x, N - 1\right) = 0\right) \Rightarrow \operatorname{ordinaryPower}\left(mu, 2^{N - 2} + 1\right) = \operatorname{bot}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.ordinaryPower_eq_bot_of_bounded_principal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

With exponent N at least two, no walk has length N-1. For each m, span the basis vectors which are endpoints of a walk of length l with m at most 2 to the power l. Two factors at the same basis index have a square supported on endpoints of walks one arrow longer. The resulting filtration is multiplicative for all degree splits. The filtration in degree 2^(N-2)+1 is zero. The existing ordinaryPower and power_le_filtration yield the bound.

**Theorem 1.8 (Bounded principal nilness implies ordinary nilpotence).**

$$\forall K \in \operatorname{Type},\; [\operatorname{Field}\left(K\right)] \forall V \in \operatorname{Type},\; [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(K, V\right)] \forall mu \in \operatorname{LinearMap}\left(K, V, \operatorname{LinearMap}\left(K, V, V\right)\right),\; \operatorname{IsEvolutionAlgebra}\left(mu\right) \Rightarrow \left(\forall N \in \mathbb{N},\; 2 \le N \Rightarrow \left(\left(\forall x \in V,\; \operatorname{principalIter}\left(mu, x, N - 1\right) = 0\right) \Rightarrow \operatorname{ordinaryPower}\left(mu, 2^{N - 2} + 1\right) = \operatorname{bot}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.evolution_bounded_principal_nilpotent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Question 15, second clause. The existing evolution-algebra predicate provides a natural basis. The bound is independent of its cardinality and hence applies to every finitely generated evolution algebra.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.Acyclic`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.Walk`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.bounded_principal_iff_no_walk`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.edge`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.evolution_bounded_principal_nilpotent`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.ordinaryPower_eq_bot_of_bounded_principal`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.principalIter`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph.principal_nil_iff_acyclic`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/NilpotencySpectrumRefutation](NilpotencySpectrumRefutation.md)

# Graph and random-walk evolution algebras

## Abstract

Question 26 for finite connected nontrivial simple graphs over the reals

**Definition 1.1 (The adjacency evolution product).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall x \in (V \to \mathbb{R}),\; \forall y \in (V \to \mathbb{R}),\; \forall j \in V,\; \operatorname{graphProduct}\left(G\right)\left(x, y, j\right) = \sum_{i \in V} \operatorname{adjMatrix}\left(\mathbb{R}, G, i, j\right) \cdot (\operatorname{x}\left(i\right) \cdot \operatorname{y}\left(i\right))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.graphProduct` (`✓ std3`).

*Citation.* Paula Cadavid; Mary Luz Rodiño Montoya; Pablo M. Rodríguez (2018). *On the isomorphisms between evolution algebras of graphs and random walks*. DOI: [10.48550/arXiv.1710.10516](https://doi.org/10.48550/arXiv.1710.10516). URL: <https://arxiv.org/abs/1710.10516v2>.

*Commentary.*

The product is the bilinear map on real coordinate vectors whose distinct coordinate basis vectors multiply to zero and whose ith square is the ith adjacency row of the finite simple graph.

**Definition 1.2 (The random-walk evolution product).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall x \in (V \to \mathbb{R}),\; \forall y \in (V \to \mathbb{R}),\; \forall j \in V,\; \operatorname{randomWalkProduct}\left(G\right)\left(x, y, j\right) = \sum_{i \in V} \frac{\operatorname{adjMatrix}\left(\mathbb{R}, G, i, j\right)}{(\operatorname{Nat.cast}\left(\operatorname{degree}\left(G, i\right)\right): \mathbb{R})} \cdot (\operatorname{x}\left(i\right) \cdot \operatorname{y}\left(i\right))$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.randomWalkProduct` (`✓ std3`).

*Citation.* Paula Cadavid; Mary Luz Rodiño Montoya; Pablo M. Rodríguez (2018). *On the isomorphisms between evolution algebras of graphs and random walks*. DOI: [10.48550/arXiv.1710.10516](https://doi.org/10.48550/arXiv.1710.10516). URL: <https://arxiv.org/abs/1710.10516v2>.

*Commentary.*

The random-walk product has the same zero mixed products, and divides the ith adjacency row by the real cast of the degree of vertex i. In the connected nontrivial case this degree is positive.

**Theorem 1.3 (Question 26).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{Nontrivial}\left(V\right)] \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] (\operatorname{Connected}\left(G\right)) \Rightarrow ((\operatorname{Isomorphic}\left(\operatorname{graphProduct}\left(G\right), \operatorname{randomWalkProduct}\left(G\right)\right)) \Leftrightarrow ((\exists d \in \mathbb{N},\; \operatorname{IsRegularOfDegree}\left(G, d\right)) \lor (\exists s \in \operatorname{Set}\left(V\right),\; \exists t \in \operatorname{Set}\left(V\right),\; (\operatorname{Nonempty}\left(s\right)) \land ((\operatorname{Nonempty}\left(t\right)) \land ((s \cup t = \operatorname{univ}\left(\right)) \land ((\operatorname{IsBipartiteWith}\left(G, s, t\right)) \land ((\exists r \in \mathbb{N},\; \forall v \in V,\; (v \in s) \Rightarrow (\operatorname{degree}\left(G, v\right) = r)) \land (\exists q \in \mathbb{N},\; \forall v \in V,\; (v \in t) \Rightarrow (\operatorname{degree}\left(G, v\right) = q)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.result` (`✓ std3`). ∎

*Resolves.* `Problems/kaygorodov2026-question-26-graph-random-walk` (proved) by `D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kaygorodov2026-question-26-graph-random-walk","declaration_gid":"D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Acknowledgement.* Paula Cadavid; Mary Luz Rodiño Montoya; Pablo M. Rodríguez (2018). *On the isomorphisms between evolution algebras of graphs and random walks*. DOI: [10.48550/arXiv.1710.10516](https://doi.org/10.48550/arXiv.1710.10516). URL: <https://arxiv.org/abs/1710.10516v2>.

*Commentary.*

An arbitrary real multiplication-preserving linear equivalence has orthogonal columns. Pulling a target basis vector back through its inverse shows that each column is supported on a single class of vertices with equal neighborhoods. A nonzero determinant term matches the vertices within those classes. Restricting the square identity to a class transports adjacency and hence degrees. Comparing squared lengths of class indicators gives the length at the head of each edge as the squared length at its tail divided by the tail degree.

Connectivity makes the positive scale constant everywhere or alternating between two nonempty degree-constant sides. Conversely, constant degree scaling in the regular case and positive real cube-root scaling on the two sides in the biregular case preserve the two products.

This settles only the isomorphism clause. The separate null-homomorphism clause in Conjecture 1 is outside this declaration. The singleton is excluded because the source convention uses positive-length connectivity and the walk product would otherwise divide by a zero degree.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.graphProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.randomWalkProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/GraphEvolutionWalkIsomorphism.result`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/NaturalBasisDerivationEquations](NaturalBasisDerivationEquations.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/RationalHassePrinciple](RationalHassePrinciple.md)

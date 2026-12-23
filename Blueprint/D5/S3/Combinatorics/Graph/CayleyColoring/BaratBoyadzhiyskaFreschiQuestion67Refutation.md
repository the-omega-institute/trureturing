# Generator-based rainbow coloring at arbitrary Cayley degree surplus

## Abstract

For each natural degree surplus there is a connected finite abelian Cayley graph with a pair that no generator-based two-edge-coloring can rainbow connect.

**Definition 1.1 (Generator-based rainbow two-coloring).**

$$\forall A \in \mathrm{Type},\; [\operatorname{AddGroup}\left(A\right)], \forall S \in \operatorname{Set}\left(A\right),\; (\operatorname{GeneratorBasedRC2}\left(S\right)) \Leftrightarrow (\exists c \in A \to A \to \operatorname{Fin}\left(2\right),\; (\forall x \in A,\; \forall y \in A,\; (\operatorname{Adj}\left(S, x, y\right)) \Rightarrow (\operatorname{c}\left(x, y\right) = \operatorname{c}\left(y, x\right))) \land ((\forall g \in A,\; (g \in S) \Rightarrow (\forall x \in A,\; \forall y \in A,\; \operatorname{c}\left(x, x + g\right) = \operatorname{c}\left(y, y + g\right))) \land (\forall x \in A,\; \forall y \in A,\; (x \ne y) \Rightarrow ((\neg (\operatorname{Adj}\left(S, x, y\right))) \Rightarrow (\exists w \in A,\; (\operatorname{Adj}\left(S, x, w\right)) \land ((\operatorname{Adj}\left(S, w, y\right)) \land (\operatorname{c}\left(x, w\right) \ne \operatorname{c}\left(w, y\right))))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.GeneratorBasedRC2` (`✓ std3`).

*Citation.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Write G(S) for SimpleGraph.addCayley S and Adj(S,x,y) for its adjacency. The color function on ordered vertex pairs is symmetric on edges, hence gives an undirected edge coloring. Each generator receives a constant color across all its translates. Distinct nonadjacent endpoints require a two-edge path of different colors. Adjacent endpoints already have a one-edge rainbow path. [Page 11](https://arxiv.org/pdf/2609.11437v1#page=11) and [Remark 1.2](https://arxiv.org/pdf/2609.11437v1#page=2).

**Definition 1.2 (The general Cayley question).**

$$(claim) \Leftrightarrow (\exists C \in \mathbb{R},\; \forall A \in \mathrm{Type},\; [\operatorname{AddGroup}\left(A\right)], [\operatorname{Fintype}\left(A\right)], \forall S \in \operatorname{Set}\left(A\right),\; (\neg (0 \in S)) \Rightarrow ((\forall g \in A,\; (g \in S) \Rightarrow (-g \in S)) \Rightarrow ((\operatorname{Connected}\left(\operatorname{G}\left(S\right)\right)) \Rightarrow ((\forall v \in A,\; \frac{\lvert A \rvert}{2} + C \le \operatorname{deg}\left(\operatorname{G}\left(S\right), v\right)) \Rightarrow (\operatorname{GeneratorBasedRC2}\left(S\right))))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.claim` (`✓ std3`).

*Citation.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Question 6.7 asks whether a universal degree surplus guarantees a generator-based rc2-coloring. The group and inverse-closed generating set are fixed in each presentation. AddGroup allows a noncommutative group in additive notation. Connectedness means every vertex is reachable from the identity. The degree is the cardinality of the neighbor set and the bound is taken in the reals. [Question 6.7](https://arxiv.org/pdf/2609.11437v1#page=12).

**Definition 1.3 (Elementary abelian layer).**

$$\forall m \in \mathbb{N},\; \operatorname{H}\left(m\right) = (\operatorname{Fin}\left(m\right) \to \operatorname{ZMod}\left(2\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.H` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

H(m) is the additive group of all functions from Fin m into ZMod 2.

**Definition 1.4 (Product group).**

$$\forall m \in \mathbb{N},\; \operatorname{A}\left(m\right) = \operatorname{ZMod}\left(4\right) \times \operatorname{H}\left(m\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.A` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

A(m) is the product of the cyclic group of order four with H(m).

**Definition 1.5 (Generators of the product graph).**

$$\forall m \in \mathbb{N},\; \forall T \in \operatorname{Finset}\left(\operatorname{H}\left(m\right)\right),\; \forall a \in \operatorname{ZMod}\left(4\right),\; \forall h \in \operatorname{H}\left(m\right),\; ((a, h) \in \operatorname{S}\left(T\right)) \Leftrightarrow ((a = 1) \lor ((a = 3) \lor ((a = 0) \land (h \in T))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.generators` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The finite set S(T) consists of all elements whose first coordinate is one or three, and those with first coordinate zero whose second coordinate belongs to T.

**Theorem 1.6 (Exact natural surplus and the obstructed pair).**

$$\forall k \in \mathbb{N},\; \exists m \in \mathbb{N},\; \exists T \in \operatorname{Finset}\left(\operatorname{H}\left(m\right)\right),\; (\neg (0 \in T)) \land ((\lvert T \rvert = k) \land ((\neg (0 \in \operatorname{S}\left(T\right))) \land ((\forall g \in \operatorname{A}\left(m\right),\; (g \in \operatorname{S}\left(T\right)) \Rightarrow (-g \in \operatorname{S}\left(T\right))) \land ((\operatorname{Connected}\left(\operatorname{G}\left(\operatorname{S}\left(T\right)\right)\right)) \land ((\forall v \in \operatorname{A}\left(m\right),\; \operatorname{deg}\left(\operatorname{G}\left(\operatorname{S}\left(T\right)\right), v\right) = \frac{\lvert \operatorname{A}\left(m\right) \rvert}{2} + k) \land ((0 \ne (2, 0)) \land ((\neg (\operatorname{Adj}\left(\operatorname{S}\left(T\right), 0, (2, 0)\right))) \land (\forall c \in \operatorname{A}\left(m\right) \to \operatorname{A}\left(m\right) \to \operatorname{Fin}\left(2\right),\; (\forall g \in \operatorname{A}\left(m\right),\; (g \in \operatorname{S}\left(T\right)) \Rightarrow (\forall x \in \operatorname{A}\left(m\right),\; \forall y \in \operatorname{A}\left(m\right),\; \operatorname{c}\left(x, x + g\right) = \operatorname{c}\left(y, y + g\right))) \Rightarrow (\forall u \in \operatorname{A}\left(m\right),\; (\operatorname{Adj}\left(\operatorname{S}\left(T\right), 0, u\right)) \Rightarrow ((\operatorname{Adj}\left(\operatorname{S}\left(T\right), u, (2, 0)\right)) \Rightarrow (\operatorname{c}\left(0, u\right) = \operatorname{c}\left(u, (2, 0)\right))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.exact_surplus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

For k choose m = k, since 2^k exceeds k, and take k elements from the nonzero elements of H(m). Negation preserves the generator set, which omits zero. Every odd-coordinate vertex is adjacent to zero. Every even-coordinate vertex is reachable through (1,0). The difference map from a vertex's neighbors to the generators is bijective. Disjointness of the two generator layers gives degree 2 times 2^m plus k, on 4 times 2^m vertices. The vertices 0 and z = (2,0) are distinct and nonadjacent. Any common neighbor u of 0 and z has first coordinate one or three. In either case 2 minus that coordinate equals the coordinate, and negation on H(m) is the identity. Therefore z - u = u. Every color function constant on generator translates assigns the same color to the two edges 0,u and u,z.

**Theorem 1.7 (Negative answer for every real threshold).**

$$\neg (\exists C \in \mathbb{R},\; \forall A \in \mathrm{Type},\; [\operatorname{AddGroup}\left(A\right)], [\operatorname{Fintype}\left(A\right)], \forall S \in \operatorname{Set}\left(A\right),\; (\neg (0 \in S)) \Rightarrow ((\forall g \in A,\; (g \in S) \Rightarrow (-g \in S)) \Rightarrow ((\operatorname{Connected}\left(\operatorname{G}\left(S\right)\right)) \Rightarrow ((\forall v \in A,\; \frac{\lvert A \rvert}{2} + C \le \operatorname{deg}\left(\operatorname{G}\left(S\right), v\right)) \Rightarrow (\operatorname{GeneratorBasedRC2}\left(S\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/barat-boyadzhiyska-freschi-2026-cayley-rainbow` (refuted) by `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barat-boyadzhiyska-freschi-2026-cayley-rainbow","declaration_gid":"D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

For any real C choose a natural number k at least C. The exact-surplus construction satisfies the proposed minimum-degree bound. The specified nonadjacent pair has equal colors on the two edges of every two-edge route in every generator-based coloring. With two colors a rainbow path between nonadjacent vertices must have exactly two edges. Thus the general fixed-presentation Cayley alternative of Question 6.7 is false. [Published question](https://arxiv.org/pdf/2609.11437v1#page=12).

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.A`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.GeneratorBasedRC2`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.H`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.exact_surplus`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.generators`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/BaratBoyadzhiyskaFreschiQuestion67Refutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/Products/CayleyIndependence](../Products/CayleyIndependence.md)

# Cameron's Question 12 on cograph power graphs

## Abstract

An induced four-cycle refutes Cameron's Question 12 about cograph power graphs.

**Definition 1.1 (The power graph).**

$$\operatorname{Pow}\left(G\right) = \operatorname{powerGraph}\left(G\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.powerGraph` (`✓ std3`).

*Citation.* Peter J. Cameron (2021). *Graphs defined on groups*. DOI: [10.48550/arXiv.2102.11177](https://doi.org/10.48550/arXiv.2102.11177). URL: <https://arxiv.org/abs/2102.11177v3>.

*Commentary.*

The vertex set consists of all the elements of a group G. Distinct elements a and b are adjacent if a raised to an integer power equals b or b raised to an integer power equals a. For finite groups this agrees with the positive-power convention, since any exponent can be replaced by a positive representative modulo the element order.

**Definition 1.2 (The embedding assertion at universe zero).**

$$\operatorname{CameronQuestion12} = (\forall V \in \operatorname{Type}\left(0\right),\; \forall Gamma \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{Cograph}\left(Gamma\right) \Rightarrow \left(\exists G \in \operatorname{FiniteGroup}\left(0\right),\; (\operatorname{Cograph}\left(\operatorname{Pow}\left(G\right)\right) \land \operatorname{IndContained}\left(Gamma, \operatorname{Pow}\left(G\right)\right))\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.CameronQuestion12` (`✓ std3`).

*Citation.* Peter J. Cameron (2021). *Graphs defined on groups*. DOI: [10.48550/arXiv.2102.11177](https://doi.org/10.48550/arXiv.2102.11177). URL: <https://arxiv.org/abs/2102.11177v3>.

*Commentary.*

Question 12 asks whether every cograph occurs as an induced subgraph in the power graph of some finite group whose power graph is also a cograph. The designated claim places both carriers in Type 0. Every finite graph can be relabeled on Fin n, and every finite group can be transported to Fin m with its multiplication. Thus Type 0 includes representatives of all finite graphs and groups up to isomorphism. Cographs are induced four-vertex path free, and induced containment requires an injective map preserving and reflecting adjacency.

**Theorem 1.3 (Induced four-cycles force induced paths).**

$$\forall G \in \operatorname{FiniteGroup},\; \operatorname{IndContained}\left(\operatorname{Cycle}\left(4\right), \operatorname{Pow}\left(G\right)\right) \Rightarrow \operatorname{IndContained}\left(\operatorname{Path}\left(4\right), \operatorname{Pow}\left(G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.induced_path_of_induced_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter J. Cameron (2021). *Graphs defined on groups*. DOI: [10.48550/arXiv.2102.11177](https://doi.org/10.48550/arXiv.2102.11177). URL: <https://arxiv.org/abs/2102.11177v3>.

*Commentary.*

For every finite group in any carrier universe, an induced four-cycle in its power graph forces an induced four-vertex path in the same power graph. The host graph need only be the full power graph of a finite group.

**Theorem 1.4 (Refutation by the four-cycle).**

$$\neg (\forall V \in \operatorname{Type}\left(0\right),\; \forall Gamma \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{Cograph}\left(Gamma\right) \Rightarrow \left(\exists G \in \operatorname{FiniteGroup}\left(0\right),\; (\operatorname{Cograph}\left(\operatorname{Pow}\left(G\right)\right) \land \operatorname{IndContained}\left(Gamma, \operatorname{Pow}\left(G\right)\right))\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.cameron_question12_false` (`✓ std3`). ∎

*Resolves.* `Problems/cameron-question-12-cograph-power-graph` (refuted) by `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.cameron_question12_false`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cameron-question-12-cograph-power-graph","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.cameron_question12_false","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter J. Cameron (2021). *Graphs defined on groups*. DOI: [10.48550/arXiv.2102.11177](https://doi.org/10.48550/arXiv.2102.11177). URL: <https://arxiv.org/abs/2102.11177v3>.

*Commentary.*

The four-cycle on Fin 4 is a cograph. It already refutes the assertion with both carriers in Type 0. The internal proof lifts the same four-cycle to any source universe and allows an independent target universe. In an induced four-cycle in a finite power graph, the generated cyclic subgroups are comparable along its sides and incomparable across its diagonals. The inclusions alternate strictly, giving two incomparable top subgroups X and Y above the two incomparable bottom subgroups.

The cyclic intersection K of X and Y has at least two distinct prime divisors by the incomparability of its two bottom subgroups. Choose a prime p whose exponent in the order of X exceeds its exponent in the order of K. Let P be the subgroup of X of full p-primary order and let Q be the subgroup of K of order q for a prime q distinct from p.

Generators of P, X, Q, Y in that order form an induced four-vertex path. The three consecutive pairs are strictly comparable. P and Q are incomparable by their distinct prime divisors, P is not contained in Y since it is not contained in K, Y is not contained in P since it contains Q, and X and Y are incomparable. The induced path contradicts the cograph condition.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.CameronQuestion12`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.cameron_question12_false`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.induced_path_of_induced_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/CameronQuestion12.powerGraph`
- Dependency: [D5/S3/Combinatorics/Graph/Cographs/CographSeinsche](../Cographs/CographSeinsche.md)

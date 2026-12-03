# Silveira–Contreras Rojas Problem 3.14

## Abstract

Completeness of the full generalized power graph is equivalent to totality of the normal-subgroup lattice.

**Definition 1.1 (The full generalized power graph).**

$$\forall G \in Type,\; [\operatorname{Group}\left(G\right)] \forall x \in G,\; \forall y \in G,\; \operatorname{fullPowerGraph}\left(G\right).\operatorname{Adj}\left(x, y\right) \Leftrightarrow \left(x \ne y \land ((\exists l \in \operatorname{List}\left(G\right),\; l \ne [] \land \left((\forall z \in G,\; z \in l \Rightarrow \left(\exists g \in G,\; g^{-1} x g = z\right)) \land \operatorname{prod}\left(l\right) = y\right)) \lor (\exists l \in \operatorname{List}\left(G\right),\; l \ne [] \land \left((\forall z \in G,\; z \in l \Rightarrow \left(\exists g \in G,\; g^{-1} y g = z\right)) \land \operatorname{prod}\left(l\right) = x\right)))\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph.fullPowerGraph` (`✓ std3`).

*Citation.* Danilo Silveira and Yerko Contreras Rojas (2026). *Generalized Power Graph of a group*. DOI: [10.48550/arXiv.2611.17525](https://doi.org/10.48550/arXiv.2611.17525). URL: <https://arxiv.org/abs/2611.17525v1>.

*Commentary.*

Every element, including the identity, is a vertex. An edge joins distinct elements when either is an ordered nonempty product of conjugates of the other. The conjugation convention is g⁻¹xg.

**Theorem 1.2 (Completeness and a chain of normal subgroups).**

$$\forall G \in Type,\; [\operatorname{Group}\left(G\right)] [\operatorname{Finite}\left(G\right)] \operatorname{fullPowerGraph}\left(G\right) = \operatorname{completeGraph}\left(G\right) \Leftrightarrow (\forall N \in \operatorname{Subgroup}\left(G\right),\; \forall M \in \operatorname{Subgroup}\left(G\right),\; \operatorname{Normal}\left(N\right) \Rightarrow \left(\operatorname{Normal}\left(M\right) \Rightarrow (N \subseteq M \lor M \subseteq N)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph.result` (`✓ std3`). ∎

*Resolves.* `Problems/silveira-contreras-2026-complete-powergraph` (proved) by `D5/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"silveira-contreras-2026-complete-powergraph","declaration_gid":"D5/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Danilo Silveira and Yerko Contreras Rojas (2026). *Generalized Power Graph of a group*. DOI: [10.48550/arXiv.2611.17525](https://doi.org/10.48550/arXiv.2611.17525). URL: <https://arxiv.org/abs/2611.17525v1>.

*Commentary.*

Problem 3.14 on page 8 asks for all finite groups whose full generalized power graph is complete. For an element x, its singleton normal closure consists exactly of the nonempty ordered products of conjugates of x. Finite order expresses the inverse of each conjugate as a nonnegative power. If a list witness is empty, its product is the identity and a list of orderOf(x) copies of x supplies a nonempty witness, including when x is the identity.

A product of conjugates of x gives y exactly when the singleton normal closure of y is contained in that of x. If the normal subgroups form a chain, the singleton closures of any distinct pair are comparable, so the pair is adjacent. If two normal subgroups are incomparable, choose an element from each set difference. The singleton closures are contained in their respective normal subgroups, which excludes both edge directions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph.fullPowerGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/PowerGraphs/SilveiraContrerasCompletePowerGraph.result`

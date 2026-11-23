# Connected zero forcing on a unicyclic graph

## Abstract

A full-cycle term and a sum over proper arcs give every coefficient of the connected zero forcing polynomial.

**Definition 1.1 (The full cycle and the proper arcs).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.unicyclicPolynomial`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.unicyclicPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

Use the order of the vertices along the supplied simple cycle. The full-cycle term is the product of the total rooted polynomials over the cycle vertices. For each distinct proper cycle arc containing at least two vertices, sum over the two omission flags at each of its endpoints. A selected interior root contributes its total polynomial. A selected endpoint contributes the state specified by its flag.

Each omitted cycle vertex must have a rooted path and contributes a factor of one. In the linear gap, including both selected endpoints, an interior position is blocked when its omitted root has a child. An endpoint is blocked when its flag specifies an omitted child. A term is allowed when no two blocked positions have distance at least two in this linear order. A failing path or gap test contributes zero.

**Theorem 1.2 (Every coefficient counts labelled connected forcing sets).**

$$\forall (V : Type u), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), [\operatorname{Fintype}\left(V\right)], [\operatorname{DecidableEq}\left(V\right)], \forall (h : \operatorname{Connected}\left(G\right)), \forall (c : \operatorname{Walk}\left(G, a, a\right)), \forall (hc : \operatorname{UniqueCycle}\left(c\right)), \forall (k : \mathbb{N}), \operatorname{coeff}\left(\operatorname{unicyclicPolynomial}\left(c, h\right), k\right) = \operatorname{coefficient}\left(G, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

For any finite vertex carrier with decidable equality, take a connected simple graph and any closed walk representing its unique undirected simple cycle. In every natural degree k, the coefficient of the formula counts the actual subsets of size k whose induced subgraph is connected and whose ordinary unique-white-neighbor forces eventually color the entire graph.

A disjoint fort rules out two separated blocked positions. When all blocked positions lie in a single vertex or two consecutive vertices, sweeps from the two selected endpoints color every cycle vertex. The remaining forces follow the attached trees. Restriction to these trees and disjoint union are inverse and preserve total size. Each forcing set has exactly one case, determined by its full cycle or proper arc and the two endpoint flags.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial.unicyclicPolynomial`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ConnectedForcingCrossingRefutation](../ConnectedForcingCrossingRefutation.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ContingentThreshold](../ContingentThreshold.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/CycleConnectedForcing](../CycleConnectedForcing.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest](NativeForest.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/RootedEnumeration](RootedEnumeration.md)

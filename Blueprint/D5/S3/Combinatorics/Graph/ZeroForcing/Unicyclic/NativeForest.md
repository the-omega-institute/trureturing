# The forest attached to the cycle

## Abstract

Deleting the edges of the unique cycle roots each remaining tree at its cycle vertex.

**Definition 1.1 (Uniqueness of the undirected cycle).**

$$\forall (V : Type u), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), \forall (c : \operatorname{Walk}\left(G, a, a\right)), \operatorname{UniqueCycle}\left(c\right) \Leftrightarrow \left(\operatorname{IsCycle}\left(c\right) \land (\forall (w : V), \forall (q : \operatorname{Walk}\left(G, w, w\right)), \operatorname{IsCycle}\left(q\right) \Rightarrow \operatorname{edgeSet}\left(q\right) = \operatorname{edgeSet}\left(c\right))\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest.UniqueCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. DOI: [10.48550/arXiv.2611.10985](https://doi.org/10.48550/arXiv.2611.10985). URL: <https://arxiv.org/abs/2611.10985v1>.

*Commentary.*

A closed walk c in G represents the unique undirected cycle when c is a simple cycle and every simple cycle, based at any vertex, has the same undirected edge set as c. For a walk p, edgeSet(p) is the set of elements of Sym2(V) in its list of traversed edges. The start and direction are free.

Delete the edges of c from the original graph. The remaining graph is a forest. Connectedness ensures that each vertex reaches a cycle vertex in its residual component. Each edge off the cycle is a bridge, so a tree component cannot join two different cycle vertices. Distances to the cycle roots orient the remaining edges from parents to children.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest.UniqueCycle`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ContingentThreshold](../ContingentThreshold.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/CycleConnectedForcing](../CycleConnectedForcing.md)

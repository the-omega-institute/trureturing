# Sedentariness of products of up to three complete graphs

## Abstract

Cartesian and direct products of up to three complete graphs have equivalent sedentariness.

Meagher, Monterde and Nguyen ask in §9, p. 27, “Is it the case that the Cartesian product of complete graphs is sedentary if and only if their direct product is?”

The theorem covers every ordered family of zero, one, two or three complete graphs, with orders at least two and with repetitions allowed. The empty product is the singleton edgeless graph with return amplitude one. Each graph is called sedentary if at each vertex there is a positive real lower bound on the modulus of the diagonal of exp(itA) for every positive real time. This uses the adjacency matrix A and the amplitude modulus.

The Cartesian walk factors into the individual complete graph walks. The direct triple proof uses a uniform lower bound of 1/59 for the pair return modulus when both orders are at least three, the strict signed dominance and common divisor tests, and the checked reciprocal polynomial certificates. A factor of order two produces a positive-time zero in both products.

The source asks about arbitrary finite families. The direct product with four or more factors of orders at least three and no common divisor of the shifted orders is outside this theorem.

In the formula, V(f) is the vertex type, O(f) is the list of shifted orders, and C(f) and D(f) are the Cartesian and direct products. S(G,u) is the positive-time sedentariness predicate defined above.

**Theorem 1.1 (Sedentariness of products of up to three complete graphs).**

$$\forall f: CompleteFamily, (\forall a \in \operatorname{O}\left(f\right), 1 \le a) \Rightarrow ((\forall u \in \operatorname{V}\left(f\right), \operatorname{S}\left(\operatorname{C}\left(f\right), u\right)) \Leftrightarrow (\forall a \in \operatorname{O}\left(f\right), 2 \le a)) \land ((\forall u \in \operatorname{V}\left(f\right), \operatorname{S}\left(\operatorname{D}\left(f\right), u\right)) \Leftrightarrow (\forall a \in \operatorname{O}\left(f\right), 2 \le a))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/Classification.complete_family_sedentariness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/Classification.complete_family_sedentariness`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification](PointwiseClassification.md)

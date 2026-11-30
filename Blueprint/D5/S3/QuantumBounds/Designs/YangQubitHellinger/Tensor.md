# Four-factor qubit tensor entries

## Abstract

Count permutations between binary words and use the order-four entries in trace contractions.

**Theorem 1.1 (Permutations between binary words).**

$$\forall n \in \mathbb{N},\; \forall u \in \operatorname{Word}\left(n\right),\; \forall v \in \operatorname{Word}\left(n\right),\; \operatorname{wordPermCount}\left(u, v\right) = \operatorname{ite}\left(\operatorname{wordWeight}\left(u\right) = \operatorname{wordWeight}\left(v\right), \operatorname{factorial}\left(\operatorname{wordWeight}\left(u\right)\right) \cdot \operatorname{factorial}\left(n - \operatorname{wordWeight}\left(u\right)\right), 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor.wordPermCount_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A transport restricts to a bijection on the one positions and a bijection on the zero positions. Conversely the two bijections glue to a unique transport. The one positions must have the same size h in both words. The two bijection sets then have sizes h factorial and (n minus h) factorial, including empty colour classes.

At order four, dividing the count by 24 gives the entry of the permutation average. Dividing by a further five gives the entry of the normalized fourth moment. In the trace of a product with a four-factor tensor, each term therefore pairs equal-weight words. The product of the four matrix entries can also be summed first against the weight of each outcome, giving the product of four ordinary trace pairings for that outcome.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor.wordPermCount_eq`
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Scalar](Scalar.md)

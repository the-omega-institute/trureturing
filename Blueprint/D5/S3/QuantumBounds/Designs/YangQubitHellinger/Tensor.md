# Four-factor qubit tensor entries

## Abstract

Count permutations between four-bit words and use their matrix entries in trace contractions.

**Theorem 1.1 (Permutations between binary words).**

$$\forall u \in \operatorname{FourWord}\left(\right),\; \forall v \in \operatorname{FourWord}\left(\right),\; \operatorname{permCount}\left(u, v\right) = \operatorname{ite}\left(\operatorname{weight}\left(u\right) = \operatorname{weight}\left(v\right), \operatorname{factorial}\left(\operatorname{weight}\left(u\right)\right) \cdot \operatorname{factorial}\left(4 - \operatorname{weight}\left(u\right)\right), 0\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor.permCount_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A permutation can carry one word to the other only when they have the same number of ones. At weight j, the ones and zeros can be matched independently, in j factorial times (4 minus j) factorial ways. The Lean proof checks every word pair over the four binary positions.

Dividing the count by 24 gives the entry of the permutation average. Dividing by a further five gives the entry of the normalized fourth moment. In the trace of a product with a four-factor tensor, each term therefore pairs equal-weight words. The product of the four matrix entries can also be summed first against the weight of each outcome, giving the product of four ordinary trace pairings for that outcome.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor.permCount_eq`
- Dependency: [D5/S3/QuantumBounds/Designs/YangQubitHellinger/Scalar](Scalar.md)

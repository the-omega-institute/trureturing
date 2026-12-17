# The mixed pair floor

## Abstract

The strict mixed-pair replay supplies the one-ninth cutoff floor.

For shifted orders two and three, the degree-nine replay polynomial from TripleFloors certifies a strict floor of one ninth for the return amplitude modulus. The weak inequality supplies the mixed-pair bound in the four-factor reduction.

Here V(2,3) is the vertex set of the direct product of complete graphs of orders three and four, and A(2,3,u,t) is its return amplitude at vertex u and real time t. The norm is the complex modulus.

**Theorem 1.1 (Mixed pair floor).**

$$\forall u \in \operatorname{V}\left(2, 3\right), \forall t \in \mathbb{R}, \frac{1}{9} \le |\operatorname{A}\left(2, 3, u, t\right)|$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor.mixedPairFloor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the hypotheses and conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor.mixedPairFloor`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorReduction](FourFactorReduction.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/TripleFloors](TripleFloors.md)

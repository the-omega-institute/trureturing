# The mixed pair floor

## Abstract

A degree-nine positivity certificate gives the mixed pair a uniform one-ninth floor.

For shifted orders two and three, the shifted numerator is 2 + 3z + 6z^4 + z^9. For a unit complex number z with real part x, the polynomial H(x) equals 81 times the squared norm of this numerator minus 144. Its degree is nine. On each of the intervals [-1,0], [0,1/2], [1/2,3/4], [3/4,1], H is a sum of nonnegative Bernstein terms. This establishes the uniform one-ninth floor for the normalized mixed pair.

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

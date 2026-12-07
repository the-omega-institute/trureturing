# The native zero-divisor graph of three finite domains

## Abstract

The six-class support graph models the actual nonzero zero divisors of a product of three finite domains.

**Theorem 1.1 (Support-preserving graph isomorphism).**

$$\forall R \in \mathit{Type},\; \forall K \in \operatorname{Fin}\left(3\right) \to \mathit{Type},\; [\operatorname{CommRing}\left(R\right)] (\forall i \in \operatorname{Fin}\left(3\right),\; [\operatorname{CommRing}\left(\operatorname{K}\left(i\right)\right)] [\operatorname{Nontrivial}\left(\operatorname{K}\left(i\right)\right)] [\operatorname{Fintype}\left(\operatorname{K}\left(i\right)\right)] [\operatorname{NoZeroDivisors}\left(\operatorname{K}\left(i\right)\right)]) \forall e \in \operatorname{RingIso}\left(R, \prod_{i \in \operatorname{Fin}\left(3\right)} \operatorname{K}\left(i\right)\right),\; \exists f \in \operatorname{GraphIso}\left(\operatorname{H}\left(\operatorname{card}\left(\operatorname{K}\left(0\right)\right) - 1, \operatorname{card}\left(\operatorname{K}\left(1\right)\right) - 1, \operatorname{card}\left(\operatorname{K}\left(2\right)\right) - 1\right), \operatorname{NativeGraph}\left(R\right)\right),\; \forall v \in \operatorname{Vertex}\left(\operatorname{card}\left(\operatorname{K}\left(0\right)\right) - 1, \operatorname{card}\left(\operatorname{K}\left(1\right)\right) - 1, \operatorname{card}\left(\operatorname{K}\left(2\right)\right) - 1\right),\; \operatorname{support}\left(e, \operatorname{value}\left(\operatorname{f}\left(v\right)\right)\right) = \operatorname{support}\left(v\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassProductRingIso.exists_support_preserving_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bilal Ahmad Rather (2026). *Combinatorial and analytic aspects of independence polynomials of zero divisor graphs*. DOI: [10.48550/arXiv.2606.04789](https://doi.org/10.48550/arXiv.2606.04789). URL: <https://arxiv.org/abs/2606.04789v1>.

*Commentary.*

A nonzero zero divisor has nonempty support because it is nonzero. Any nonzero annihilator supplies a coordinate outside that support. Conversely, a tuple on a nonempty proper support is nonzero and is annihilated by the tuple with a one at an omitted coordinate and zeros elsewhere. A support fiber is indexed by the product of the numbers of nonzero values at its occupied coordinates. Multiplication vanishes exactly when the supports are disjoint, which also forces the two vertices to be distinct.

For distinct primes p, q and r, use the public Chinese remainder equivalence to identify ZMod (pqr) with the product of ZMod p, ZMod q and ZMod r. The resulting graph isomorphism has weights p-1, q-1 and r-1. This realizes the six classes of Rather's Theorem 4.1 on the actual ring vertices. https://arxiv.org/abs/2606.04789v1

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassProductRingIso.exists_support_preserving_iso`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroDivisor/RatherProblemOne](RatherProblemOne.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroDivisor/SixClassSupportGraph](SixClassSupportGraph.md)

# Prime-power divisibility in integral normal Cayley graphs

## Abstract

Ordered tuples in a finite integral normal Cayley graph determine prime-power spectral divisibility and, with the determinant, exact common finite valuation.

**Theorem 1.1 (Prime-power divisibility of the adjacency spectrum).**

$$\forall G \in Type,\; [\operatorname{Group}\left(G\right)] [\operatorname{Fintype}\left(G\right)] [\operatorname{DecidableEq}\left(G\right)] \forall S \in \operatorname{Set}\left(G\right),\; [\operatorname{DecidablePred}\left(\Lambda x\mapsto x \in S\right)] \neg 1 \in S \Rightarrow (\forall s \in G,\; s \in S \Rightarrow \operatorname{inv}\left(s\right) \in S) \Rightarrow (\forall g \in G,\; \forall s \in G,\; s \in S \Rightarrow g \times s \times \operatorname{inv}\left(g\right) \in S) \Rightarrow \forall p \in \mathbb{N},\; \forall r \in \mathbb{N},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)] \operatorname{IntegralSpectrum}\left(\operatorname{adjMatrix}\left(\operatorname{mulCayley}\left(S\right), \mathbb{C}\right)\right) \Rightarrow (\operatorname{SpectrumDivisible}\left(\operatorname{adjMatrix}\left(\operatorname{mulCayley}\left(S\right), \mathbb{C}\right), p, r\right) \Leftrightarrow (\forall g \in G,\; p^{r \times (\operatorname{padicValNat}\left(p, \operatorname{FintypeCard}\left(G\right)\right) + 1) - \operatorname{padicValNat}\left(p, \operatorname{FintypeCard}\left(G\right)\right)} \mid \operatorname{tupleCount}\left(S, \operatorname{padicValNat}\left(p, \operatorname{FintypeCard}\left(G\right)\right) + 1, g\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum.complex_cayley_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

Let G be a finite group and S an inverse-closed, conjugation-invariant subset omitting the identity. The matrix is the adjacency matrix of Mathlib's multiplicative Cayley graph. IntegralSpectrum requires each complex eigenvalue to be the cast of an integer. SpectrumDivisible requires that integer to be a multiple of the given prime power. The count at g is the number of ordered tuples of elements of S whose product in list order is g.

For a prime p and a natural exponent r, let v be the p-adic valuation of the group order and m = v + 1. The trace of the m-th adjacency power composed with translation by the inverse of the endpoint is the group order times the tuple count. When the eigenvalues are divisible by the prime power, the twisted trace is divisible by its m-th power. This follows by scaling the adjacency matrix and using the integrality of the twisted trace for a commuting finite-order translation. Removing the valuation of the group order leaves the divisibility exponent rm minus v, computed by natural subtraction.

Conversely, divisibility of every endpoint count gives the same divisibility of every entry of the adjacency power by translation invariance. The divided matrix has integer entries, so each eigenvalue of the divided matrix is an algebraic integer. For an integer adjacency eigenvalue the corresponding divided eigenvalue is rational, hence an integer. Since m = v + 1, the resulting divisibility of the m-th power forces divisibility of the eigenvalue by the original prime power. At r = 0 the exponent rm minus v is zero, so the tuple condition is automatic because its modulus is one.

**Theorem 1.2 (Exact common finite valuation).**

$$\forall G \in Type,\; [\operatorname{Group}\left(G\right)] [\operatorname{Fintype}\left(G\right)] [\operatorname{DecidableEq}\left(G\right)] \forall S \in \operatorname{Set}\left(G\right),\; [\operatorname{DecidablePred}\left(\Lambda x\mapsto x \in S\right)] \neg 1 \in S \Rightarrow (\forall s \in G,\; s \in S \Rightarrow \operatorname{inv}\left(s\right) \in S) \Rightarrow (\forall g \in G,\; \forall s \in G,\; s \in S \Rightarrow g \times s \times \operatorname{inv}\left(g\right) \in S) \Rightarrow \forall p \in \mathbb{N},\; \forall r \in \mathbb{N},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)] \operatorname{IntegralSpectrum}\left(\operatorname{adjMatrix}\left(\operatorname{mulCayley}\left(S\right), \mathbb{C}\right)\right) \Rightarrow (\operatorname{FiniteEqualValuation}\left(\operatorname{adjMatrix}\left(\operatorname{mulCayley}\left(S\right), \mathbb{C}\right), p, r\right) \Leftrightarrow ((\forall g \in G,\; p^{r \times (\operatorname{padicValNat}\left(p, \operatorname{FintypeCard}\left(G\right)\right) + 1) - \operatorname{padicValNat}\left(p, \operatorname{FintypeCard}\left(G\right)\right)} \mid \operatorname{tupleCount}\left(S, \operatorname{padicValNat}\left(p, \operatorname{FintypeCard}\left(G\right)\right) + 1, g\right)) \land \operatorname{det}\left(\operatorname{adjMatrix}\left(\operatorname{mulCayley}\left(S\right), \mathbb{Z}\right)\right) \neq 0 \land \operatorname{padicValInt}\left(p, \operatorname{det}\left(\operatorname{adjMatrix}\left(\operatorname{mulCayley}\left(S\right), \mathbb{Z}\right)\right)\right) = r \times \operatorname{FintypeCard}\left(G\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum.complex_cayley_equal_valuation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

Under the same hypotheses, FiniteEqualValuation requires every complex eigenvalue to be the cast of a nonzero integer whose p-adic valuation equals r. This is equivalent to all the tuple congruences together with nonvanishing of the integer adjacency determinant and valuation r times the group order.

The determinant is the product of the integer characteristic roots with multiplicities. The tuple congruences bound each root valuation below by r, and the nonzero determinant rules out zero roots. The valuation of the determinant equals the sum of the root valuations, so equality with r times the number of vertices forces equality at each root.

At r = 0 the criterion reduces to a nonzero integer adjacency determinant prime to p. For the Cayley graph on the two-element group generated by its nonidentity element, the eigenvalues are 1 and −1 and the determinant is −1. Both criteria therefore hold at r = 0 for every prime p.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum.complex_cayley_equal_valuation_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum.complex_cayley_iff`
- Dependency: [D5/S3/LinearAlgebra/Matrix/SpectralIntegrality](../../../LinearAlgebra/Matrix/SpectralIntegrality.md)

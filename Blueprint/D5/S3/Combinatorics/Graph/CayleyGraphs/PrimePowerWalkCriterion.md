# A prime-power walk criterion for integral Cayley graphs

## Abstract

Ordered generator tuples detect prime-power divisibility in every finite integral Cayley graph.

**Theorem 1.1 (Prime-power divisibility from ordered tuple counts).**

$$\forall G \in Type,\; [\operatorname{Group}\left(G\right)] [\operatorname{Fintype}\left(G\right)] [\operatorname{DecidableEq}\left(G\right)] \forall S \in \operatorname{Set}\left(G\right),\; [\operatorname{DecidablePred}\left(\lambda x\mapsto x \in S\right)] \neg (1 \in S) \Rightarrow (\forall s \in G,\; s \in S \Rightarrow \operatorname{inv}\left(s\right) \in S) \Rightarrow \forall p \in \mathbb{N},\; \forall r \in \mathbb{N},\; [\operatorname{Fact}\left(\operatorname{Prime}\left(p\right)\right)] 1 \le r \Rightarrow \operatorname{IntegralSpectrum}\left(\operatorname{adjMatrix}\left(\operatorname{mulCayley}\left(S\right), \mathbb{C}\right)\right) \Rightarrow (\operatorname{SpectrumDivisible}\left(\operatorname{adjMatrix}\left(\operatorname{mulCayley}\left(S\right), \mathbb{C}\right), p, r\right) \Leftrightarrow (\forall g \in G,\; p^{r \times ((r \times (\operatorname{FintypeCard}\left(G\right) - 1) + 1) - \operatorname{FintypeCard}\left(G\right) + 1)} \mid \operatorname{tupleCount}\left(S, r \times (\operatorname{FintypeCard}\left(G\right) - 1) + 1, g\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerWalkCriterion.complex_cayley_prime_power_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

Let G be a finite group and S an inverse-closed subset omitting the identity. The Cayley graph has an edge from x to y exactly when the left difference of x and y lies in S. The count at g is the number of ordered tuples of elements of S whose product in list order is g. IntegralSpectrum requires each complex adjacency eigenvalue to be the cast of an integer. SpectrumDivisible requires that integer to be a multiple of the given prime power.

For group order n, prime p and positive exponent r, set m = r(n − 1) + 1 and k = r(m − n + 1). Every entry of the m-th adjacency power is the tuple count at the left difference of its two vertices. For the induction step write the first intermediate vertex as x times the first generator. Summing over its allowed values gives the same recurrence as splitting the first generator off a tuple. At length zero the empty tuple has product the identity.

The integer-matrix criterion identifies divisibility by p to the r across the integral spectrum with entrywise divisibility by p to the k. Every tuple count occurs in the identity row, which determines the remaining entries through the same left differences. For n = 1 the test uses length 1 and exponent r. For r = 1 it uses length n and exponent 1.

For conjugation-invariant S, the normal-case trace criterion uses length one plus the p-adic valuation of the group order. The arbitrary-set criterion concerns divisibility, which also allows zero eigenvalues. The determinant supplies separate information for checking exact common finite valuation.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerWalkCriterion.complex_cayley_prime_power_iff`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum](PrimePowerSpectrum.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/PrimePowerDivisibility](../../../LinearAlgebra/Matrix/PrimePowerDivisibility.md)

# A partial prime divisor criterion for direct products

## Abstract

A partial prime divisor gives a uniform return floor for complete graph products.

A shifted order is the order of a complete graph minus one. Fix an exceptional shifted order a ≥ 2 and a finite list bs of shifted orders b ≥ 2. A prime p divides each b in bs, and the square of a in the residue field modulo p differs from one. The graph in the theorem starts with the complete graph of order c + 1 and forms successive direct products with the complete factors from l in reverse list order. In the formula, L and B denote the lists l and bs, append adds one shifted order at the end, and Perm is list permutation. G(c,L) and V(c,L) denote the graph and its vertex type, and A denotes the return amplitude. The permutation hypothesis allows every factor ordering, including repetitions. The return amplitude at a vertex is the corresponding diagonal entry of the exponential of i times the time times the adjacency matrix.

**Theorem 1.1 (One positive return floor for every factor ordering, vertex, and real time).**

$$\forall a,p \in \mathbb{N}, \forall B \in \operatorname{List}\left(\mathbb{N}\right), (\operatorname{Prime}\left(p\right) \land 2 \le a \land (\forall b \in B, 2 \le b \land p \mid b) \land a^{2} \neq 1 \pmod{p}) \Rightarrow \exists C \in \mathbb{R}, 0 < C \land (\forall c \in \mathbb{N}, \forall L \in \operatorname{List}\left(\mathbb{N}\right), \operatorname{Perm}\left(\operatorname{append}\left(L, c\right), \operatorname{append}\left(B, a\right)\right) \Rightarrow \forall u \in \operatorname{V}\left(c, L\right), \forall t \in \mathbb{R}, C \le \left\lVert \operatorname{A}\left(\operatorname{G}\left(c, L\right), u, t\right) \right\rVert)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PartialPrimeDivisor.productGraph_floor_of_perm_partial_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

If M is the product of the current shifted orders, the shifted numerator P is monic of degree 2M. Adding a shifted order b replaces P by P(X^b) plus b times its reciprocal multiplied by X^((b−1)M). The added term has smaller degree. When p divides b, both the numerator and its reciprocal reduce to their preceding values with X replaced by X^b.

For the singleton a the numerator is X^(a−1) times (X^(a+1) + a) and its reciprocal is 1 + aX^(a+1). The residue condition gives a Bézout combination of X^(a+1) + a and the reciprocal using the invertible constant 1 − a². The reciprocal also has constant term one. Thus the reduced numerator and reciprocal are coprime, and the power substitutions preserve coprimality.

Reciprocal coprimality excludes unit-circle zeros of the integral numerator. Evaluating at exp(it) gives the normalized return spectrum multiplied by a phase and the product of the factor orders. The spectrum is continuous, periodic, and independent of the vertex and factor order. Its modulus has a positive minimum over one period, which gives the same floor for every ordering.

When p does not divide a, the criterion yields a new sufficient condition, including families whose shifted orders have no common divisor greater than one. When p divides a, the residue hypothesis holds automatically and the criterion overlaps Corollary 5.13 of Meagher, Monterde and Nguyen. The implication applies to every nonempty product meeting the hypotheses, including the singleton. The unrestricted finite-family equivalence remains open.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/PartialPrimeDivisor.productGraph_floor_of_perm_partial_prime`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor](CommonDivisor.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorPolynomial](FourFactorPolynomial.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorReduction](FourFactorReduction.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra](GraphSpectra.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/PointwiseClassification](PointwiseClassification.md)

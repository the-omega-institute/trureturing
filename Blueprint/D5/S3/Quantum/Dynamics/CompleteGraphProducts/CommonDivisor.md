# Monic reciprocal reduction and the common divisor case

## Abstract

A common prime in the shifted orders excludes unit circle roots for sorted triples.

A unit-circle root of a monic integral polynomial also vanishes on its reciprocal by complex conjugation. The root's monic integral minimal polynomial divides both and preserves positive degree after reduction. Coprimality after reduction rules out that root.

If a prime divides the three shifted orders, the integral numerator reduces to a monomial and the reciprocal reduces to one. This unit-circle exclusion is the three-factor specialization of Lemma 5.11 of Meagher, Monterde and Nguyen. Their Theorem 5.12 applies the lemma to connected, integral, walk-regular graphs whose non-valency eigenvalue multiplicities share a divisor greater than one. Corollary 5.13 gives the common-gcd family of direct products of complete graphs.

In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and Exceptional is the specified residual domain.

**Theorem 1.1 (Triple laurent nonzero of common gcd).**

$$\forall a, b, c\in \mathbb{N}, ((2 \le a) \land (a \le b) \land (b \le c)) \Rightarrow (\operatorname{gcd}\left(a, b, c\right) \neq 1) \Rightarrow \forall z\in \mathbb{C}, (\left\lVert z \right\rVert = 1) \Rightarrow \operatorname{L}\left(a, b, c, z\right) \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor.triple_laurent_nonzero_of_common_gcd` (`✓ std3`). ∎

*Citation.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor.triple_laurent_nonzero_of_common_gcd`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/ReciprocalPolynomial](ReciprocalPolynomial.md)

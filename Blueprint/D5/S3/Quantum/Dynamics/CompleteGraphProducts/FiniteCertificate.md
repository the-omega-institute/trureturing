# Exact reciprocal certificates for the 104 residual triples

## Abstract

A kernel checked Bezout checker certifies modular coprimality in the residual triple range.

The certificate domain is every triple satisfying 2 ≤ a ≤ b ≤ c ≤ 59, 2abc ≤ (a + 1)(b + 1)(c + 1), and gcd(a,b,c) = 1. The checker certifies 104 pairs of shifted polynomials P and Q = reverse(P), including the row at (2,3,59). Lean checks that the verified rows exhaust the specified domain.

Each row supplies coefficient lists for U, V and W and the kernel checks UP + VQ = 1 + 65537W. The verifier checks integer evaluations at base 2^48 and bounds the coefficient sums on both sides below that base. This rules out carries and proves the polynomial identity. Reduction then yields Bézout coprimality, and the monic reciprocal reduction lemma excludes a root at every complex phase of modulus one.

In the formulas, K gives a complete graph of the indicated order, Direct and Box give graph products, A gives a diagonal adjacency return amplitude, and S gives vertex sedentariness. E(t,x) is exp(itx). P and L denote the shifted polynomial and unshifted Laurent numerator. Eval is polynomial evaluation, Rev is reversal, Red is reduction modulo 65537, and Exceptional is the specified residual domain.

**Theorem 1.1 (Exceptional triples reciprocal coprime mod 65537).**

$$\forall a, b, c\in \mathbb{N}, (\operatorname{Exceptional}\left(a, b, c\right)) \Rightarrow \operatorname{Coprime}\left(\operatorname{Red}\left(\operatorname{P}\left(a, b, c\right)\right), \operatorname{Red}\left(\operatorname{Rev}\left(\operatorname{P}\left(a, b, c\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FiniteCertificate.exceptional_triples_reciprocal_coprime_mod_65537` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

**Theorem 1.2 (Exceptional triples laurent nonzero).**

$$\forall a, b, c\in \mathbb{N}, (\operatorname{Exceptional}\left(a, b, c\right)) \Rightarrow \forall z\in \mathbb{C}, (\left\lVert z \right\rVert = 1) \Rightarrow \operatorname{L}\left(a, b, c, z\right) \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FiniteCertificate.exceptional_triples_laurent_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the graph and parameter conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FiniteCertificate.exceptional_triples_laurent_nonzero`
- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FiniteCertificate.exceptional_triples_reciprocal_coprime_mod_65537`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor](CommonDivisor.md)

# Sparse reciprocals and power substitution

## Abstract

Sparse reciprocal polynomial bridges for the arity-four certificate.

Each shifted spectral term is a monomial. The kernel compares the sparse terms after stretching by the stride, with multiplicities preserved when exponents coincide. Integral reversal commutes with stretching by a positive stride because the degree and each exponent scale by the same factor. The power substitution over the residue ring then sends the compressed Bézout identity to the symbolic one.

In the checker, evaluation at one bounds the coefficients of both sides of the integral Bézout identity. Each coefficient fits within a radix digit. Equality at the radix proves equality of polynomials, and reducing the identity modulo the witness prime proves coprimality.

**Theorem 1.1 (Coprimality after stretching).**

$$H \Rightarrow C$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateSupport.four_coprime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

H gives the ordered triple, positive stride, sparse term permutation and compressed modular reciprocal coprimality. C gives coprimality of the reductions of the symbolic four-factor numerator and its integral reverse.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateSupport.four_coprime`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FiniteCertificate](FiniteCertificate.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorPolynomial](FourFactorPolynomial.md)

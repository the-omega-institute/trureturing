# Distinct-part and reciprocal partition kernels

## Abstract

The reciprocal distinct-part partition series becomes the distinct odd-part series after a parity twist.

**Theorem 1.1 (Reciprocity and nonnegative coefficients after the parity twist).**

$$\begin{aligned}P\left(z\right) \cdot R\left(-z\right) = 1\\\forall n \in \mathbb{N},\; (-1)^{n} \cdot q^{*}\left(n\right) = \operatorname{coeff}\left(R, n\right)\\\forall n \in \mathbb{N},\; 3 \le n \Rightarrow 1 \le (-1)^{n} \cdot q^{*}\left(n\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DirichletInverse/SchmidtPartitionKernels.kernel_properties` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2026). *Magic partition functions: Sign smoothing convolutions with Dirichlet invertible arithmetic functions*. DOI: [10.48550/arXiv.2603.06890](https://doi.org/10.48550/arXiv.2603.06890). URL: <https://arxiv.org/abs/2603.06890v1>.

*Commentary.*

The product over all positive parts defines the distinct-part series. The product over odd positive parts has nonnegative coefficients and unit constant term. Substituting minus the variable in that odd-part series gives the reciprocal of the distinct-part series by cancellation of the even factors.

The parity-twisted reciprocal coefficient is at least one for every index from three onward. An odd index has the one-part partition. An even index at least four is the sum of one and a distinct odd part. Both nonnegative kernels have absolutely convergent coefficient sums at every real radius strictly between zero and one.

## References

- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtPartitionKernels.kernel_properties`

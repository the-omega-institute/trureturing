# An elementary bounded counterexample to Schmidt’s Theorem 1.4

## Abstract

For the input with values 2 and 10, c₁[g](n) and (−1)ⁿ c₂[g](n) each take both strict signs beyond every cutoff.

**Theorem 1.1 (The bounded input refutes both eventual sign conclusions).**

$$\exists f \in \operatorname{ArithmeticFunction}\left(\mathbb{R}\right),\; \exists g \in \operatorname{ArithmeticFunction}\left(\mathbb{R}\right),\; \begin{aligned}f\left(1\right) = 2 \land f\left(2\right) = 10 \land (\forall n \in \mathbb{N},\; 3 \le n \Rightarrow f\left(n\right) \le 10 \cdot \operatorname{abs}\left(q^{*}\left(n\right)\right))\\f * g = 1 \land g * f = 1\\\operatorname{BothSigns}\left(\left(c_{1}\right)\left(g\right)\right) \land \operatorname{BothSigns}\left(\operatorname{Sequence}\left(n, (-1)^{n} \cdot \left(c_{2}\right)\left(g, n\right)\right)\right)\\\neg (\exists N \in \mathbb{N},\; \forall n \in \mathbb{N},\; N \le n \Rightarrow \operatorname{sgn}\left(\left(c_{2}\right)\left(g, n + 1\right)\right) = -\operatorname{sgn}\left(\left(c_{2}\right)\left(g, n\right)\right)) \land \neg (\exists N \in \mathbb{N},\; \exists s \in \mathbb{R},\; \forall n \in \mathbb{N},\; N \le n \Rightarrow \operatorname{sgn}\left(\left(c_{1}\right)\left(g, n\right)\right) = s)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/DirichletInverse/SchmidtBoundedCorrection.theorem_1_4_A_and_B_fail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Maxie Dion Schmidt (2026). *Magic partition functions: Sign smoothing convolutions with Dirichlet invertible arithmetic functions*. DOI: [10.48550/arXiv.2603.06890](https://doi.org/10.48550/arXiv.2603.06890). URL: <https://arxiv.org/abs/2603.06890v1>.

*Commentary.*

The input equals two at odd positive indices and ten at even positive indices. It takes both values and satisfies the magnitude growth bound with constant ten from three onward. The inverse is for Dirichlet convolution and has magnitude at most the square of the index.

The first ordinary convolution uses the coefficients of the distinct-part Euler product. The second uses those of its reciprocal. The sum defining each convolution starts at one. At zero the source sign function is plus one, and elsewhere it is absolute value divided by the argument.

Summing the Abel series over all positive odd dilations cancels every coefficient away from powers of two. For sufficiently large sample indices, the even and odd subsequences have opposite signs and a quadratic lower bound on their magnitudes in the reciprocal sample scale. A one-sided bound on the original Abel series would give a linear bound on that side for the dilation sum. The positive partition kernels then transfer oscillation to the first convolution and to the parity-twisted second convolution.

Both sequences take both strict signs beyond every cutoff. Eventual alternation of the untwisted second sign would make its sign times the parity factor constant there. At nonzero coefficients that product is the sign of the twisted coefficient.

[Elementary proof in the correction dossier](../../../../../Problems/schmidt-2026-bounded-sign-smoothing-correction.md)

## References

- Truth anchor: `D5/S3/Arith/DirichletInverse/SchmidtBoundedCorrection.theorem_1_4_A_and_B_fail`
- Dependency: [D5/S3/Arith/DirichletInverse/SchmidtPartitionKernels](SchmidtPartitionKernels.md)

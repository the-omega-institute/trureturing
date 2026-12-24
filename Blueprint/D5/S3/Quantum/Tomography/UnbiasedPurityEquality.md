# States attaining the joint purity bound of two unbiased bases

## Abstract

Outside dimension two, the joint purity bound for two mutually unbiased bases is attained only at the basis projectors.

**Theorem 1.1 (The bound and its equality case).**

$$\begin{aligned}\forall d\in \mathbb{N}, \forall B,C\in \operatorname{RankOneContext}\left(d\right), (\forall j \in \operatorname{Fin}\left(d\right),\; \forall k \in \operatorname{Fin}\left(d\right),\; \operatorname{overlap}\left(B, C, j, k\right) = \frac{1}{d}) \Rightarrow\\\forall \rho\in \operatorname{Matrix}\left(\operatorname{Fin}\left(d\right), \operatorname{Fin}\left(d\right), \mathbb{C}\right), ((\operatorname{IsHermitian}\left(\rho\right)) \land (\operatorname{Tr}\left(\rho\right) = 1)) \Rightarrow\\\begin{aligned}(\sum_{j\in \operatorname{Fin}\left(d\right)} \operatorname{Re}\left(\operatorname{Tr}\left(B\left(j\right) \rho\right)\right)^{2}+\sum_{k\in \operatorname{Fin}\left(d\right)} \operatorname{Re}\left(\operatorname{Tr}\left(C\left(k\right) \rho\right)\right)^{2} \le \operatorname{Re}\left(\operatorname{Tr}\left(\rho \rho\right)\right)+\frac{1}{d}) \land\\(\operatorname{PosSemidef}\left(\rho\right) \Rightarrow ((\operatorname{Re}\left(\operatorname{Tr}\left(\rho \rho\right)\right)+\frac{1}{d} \le 1+\frac{1}{d}) \land\\((d \ne 2) \Rightarrow ((\sum_{j\in \operatorname{Fin}\left(d\right)} \operatorname{Re}\left(\operatorname{Tr}\left(B\left(j\right) \rho\right)\right)^{2}+\sum_{k\in \operatorname{Fin}\left(d\right)} \operatorname{Re}\left(\operatorname{Tr}\left(C\left(k\right) \rho\right)\right)^{2} = 1+\frac{1}{d}) \Leftrightarrow ((\exists j \in \operatorname{Fin}\left(d\right),\; \rho = B\left(j\right)) \lor (\exists k \in \operatorname{Fin}\left(d\right),\; \rho = C\left(k\right)))))))\end{aligned}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/UnbiasedPurityEquality.unbiased_purity_sum_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shengjun Wu; Sixia Yu; Klaus Mølmer (2009). *Entropic uncertainty relation for mutually unbiased bases*. DOI: [10.1103/PhysRevA.79.022104](https://doi.org/10.1103/PhysRevA.79.022104). URL: <https://arxiv.org/abs/0811.2298>.

*Commentary.*

A rank-one context of dimension d is an orthonormal basis of complex d-space, recorded by the d projectors onto its vectors, written here B(j) and C(k). The number overlap(B, C, j, k) is the real part of the trace of B(j)C(k), the squared modulus of the inner product of the two basis vectors, so the hypothesis says that the bases are mutually unbiased. For a density matrix ρ, the real part of the trace of B(j)ρ is the probability of outcome j in the first basis. The first inequality needs only that ρ is Hermitian of trace one. For density matrices it is the case of two bases of Theorem 1 of Wu, Yu and Mølmer. The description of the equality case is derived here.

Write a(i) and b(j) for the numbers Tr(B(i)ρ) and Tr(C(j)ρ), and let R be ρ minus its diagonal parts in the two bases plus 1/d times the identity. Unbiasedness makes R orthogonal to all 2d projectors, so the squared Hilbert-Schmidt norm of R is the difference of the two sides of the first inequality. The purity Tr(ρρ) is the sum over i and j of Tr(B(i)ρC(j)ρ). If ρ is positive semidefinite, each term is at most a(i)b(j), and these products add up to 1. This gives the second inequality.

Suppose that ρ is positive semidefinite and the total is 1 + 1/d. Then the purity is 1, so every term equals a(i)b(j), and R = 0. The equation R = 0 gives B(i)ρC(j) = (a(i) + b(j) - 1/d)B(i)C(j). With x(i) = d a(i) and y(j) = d b(j), comparing the two expressions for the terms gives d x(i)y(j) = (x(i) + y(j) - 1)^2 for all i and j. The x(i) have mean 1, and so do the y(j). If no x(i) and no y(j) equals 1, some x(i) lies below 1 and some above, so both roots of the quadratic occur. Their sum 2 + (d - 2)y(j) does not depend on j. As d is not 2, all y(j) agree and equal their mean 1, a contradiction. If some y(j) equals 1, then d x(i) = x(i)^2, so each a(i) is 0 or 1 and one of them is 1. A state of purity 1 with a(i) = 1 is B(i). The case x(i) = 1 is symmetric. Conversely, for the state B(i) the two sums are 1 and 1/d.

Dimension two must be excluded. For the standard and the Hadamard basis the pure state with amplitudes 3/5 and 4/5 has probabilities 9/25, 16/25 and 49/50, 1/50. The squares add up to 3/2 = 1 + 1/2, and the state belongs to neither basis. More generally, in dimension two all pure states on the great circle of the Bloch sphere through the two bases attain the bound.

The other hypotheses are needed too, as examples computed by hand show. Without positivity, take d = 3 and let ρ be diagonal in the first basis. The entries 2/3, 2/3, -1/3 give trace 1, purity 1 and total 1 + 1/3, but ρ is not a projector, so the equality criterion fails. The entries 2, -1, 0 give purity 5, so the second inequality fails. Without unbiasedness, take C = B and d at least 2. A projector of the basis then has total 2, which exceeds 1 + 1/d.

## References

- Truth anchor: `D5/S3/Quantum/Tomography/UnbiasedPurityEquality.unbiased_purity_sum_equality`
- Dependency: [D5/S3/Quantum/Tomography/RankOneContextCommutator](RankOneContextCommutator.md)

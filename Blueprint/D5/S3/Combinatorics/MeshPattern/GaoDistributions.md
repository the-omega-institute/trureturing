# Exact coefficients for separable mesh distributions

## Abstract

Exact coefficients for separable mesh distributions.

**Theorem 1.1 (Finite histogram domain).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.registeredDomain_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoDistributions.registeredDomain_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For every positive size n, membership in the finite domain is equivalent to coefficient one at the unmarked state and total degree-one and degree-two masses n and n choose two.

For every size n, sign and target vector, the signed histogram sums over cuts i with 0 < i < n and vector pairs from the registered domains of sizes i and n − i. Each pair whose transition convolution equals the target contributes the sum of its left singleton and opposite-sign counts, multiplied by its unrestricted right count. Other pairs contribute zero. Both children have positive size, so the registered domains agree with the vector domains in the defining recurrence.

For either sign, the transition convolution of vectors in the registered domains of sizes i and j belongs to the registered domain of size i + j. Membership forces both sizes to be positive. The general convolution closure applies because the transition adds degrees at total degree at most two and is absent above two.

**Theorem 1.2 (Exact bivariate coefficient).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.gaoCoefficient_eq_literal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoDistributions.gaoCoefficient_eq_literal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For every finite mask R and all natural numbers n and k, the recurrence coefficient equals zero at n equal to zero and otherwise equals the number of length-n permutations avoiding 2413 and 3142 with exactly k literal occurrences of the increasing mesh pattern with mask R.

Apply the coefficient identity to each mask in the representative table to obtain its full bivariate distribution. The thirteen increasing representatives are S3, S4, S6, S7, S8, S15, S81, S85, S89, S93, S97, S101 and S109.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.gaoCoefficient_eq_literal`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.registeredDomain_spec`
- Dependency: [D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates](ConcreteMarkingStates.md)

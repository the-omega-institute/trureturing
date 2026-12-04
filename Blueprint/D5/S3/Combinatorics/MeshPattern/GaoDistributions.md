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

**Theorem 1.2 (Coefficient recurrence on finite domains).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.signedHistogram_registered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoDistributions.signedHistogram_registered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For each size n, sign and target vector, sum over every cut strictly between zero and n and the two finite vector domains. When the transition convolution produces the target vector, multiply the singleton or opposite-sign left histogram by the unrestricted right histogram.

**Theorem 1.3 (Exact bivariate coefficient).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.gaoCoefficient_eq_literal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoDistributions.gaoCoefficient_eq_literal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For every finite mask R and all natural numbers n and k, the recurrence coefficient equals zero at n equal to zero and otherwise equals the number of length-n permutations avoiding 2413 and 3142 with exactly k literal occurrences of the increasing mesh pattern with mask R.

**Theorem 1.4 (Thirteen source representatives).**

Lean statement: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.registered_coefficients`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeshPattern/GaoDistributions.registered_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* A. L. L. Gao, S. Kitaev, Y.-X. Li, Y. Li (2026). *Distributions of mesh patterns of short lengths on separable permutations*. DOI: [10.48550/arXiv.2610.08865](https://doi.org/10.48550/arXiv.2610.08865). URL: <https://arxiv.org/abs/2610.08865v1>.

*Commentary.*

For every index of the thirteen-mask table and every natural size n and occurrence count k, the recurrence is exactly the literal coefficient at the mask in that entry.

## References

- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.gaoCoefficient_eq_literal`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.registeredDomain_spec`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.registered_coefficients`
- Truth anchor: `D5/S3/Combinatorics/MeshPattern/GaoDistributions.signedHistogram_registered`
- Dependency: [D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates](ConcreteMarkingStates.md)

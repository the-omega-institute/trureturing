# Complex spectral powers and Hilbert-Schmidt Lipschitz estimate

## Abstract

Supported complex spectral powers satisfy rectangular Gram transport and a uniform Hilbert-Schmidt Lipschitz bound.

**Definition 1.1 (Supported scalar complex power).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.scalarPosPower`

*Formalization.* `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.scalarPosPower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For complex z and real x, scalarPosPower z x equals exp((log x) z) for x > 0 and 0 for x <= 0.

**Theorem 1.2 (Exact scalar Lipschitz inequality).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.norm_scalarPosPower_sub_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.norm_scalarPosPower_sub_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real t and nonnegative a, b, |a^(1 - i t) - b^(1 - i t)| <= sqrt(1 + t^2) |a - b|. On positive intervals the derivative has constant modulus sqrt(1 + t^2), and the zero endpoint satisfies |b^(1 - i t)| = b.

**Definition 1.3 (Squared Hilbert-Schmidt norm).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.hsNormSq`

*Formalization.* `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.hsNormSq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The squared Hilbert-Schmidt norm of a finite complex matrix is the sum of squared moduli of its entries, equal to Re Tr(A A*) and Re Tr(A* A).

**Definition 1.4 (Supported matrix complex power).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.posPower`

*Formalization.* `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.posPower` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a positive semidefinite complex matrix M and complex exponent z, posPower M hM z applies scalarPosPower z to the eigenvalues of M in a spectral decomposition, vanishing identically on the kernel.

**Theorem 1.5 (Rectangular Gram power transport).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.gram_power_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.gram_power_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite rectangular complex matrix X and complex exponent alpha, X (X* X)^(-alpha) X* = (X X*)^(1 - alpha). Orthonormal left singular vectors built from the positive eigenvectors of X* X diagonalize X X* with the same positive eigenvalues.

**Theorem 1.6 (Hilbert-Schmidt spectral Lipschitz estimate).**

Lean statement: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.hsNormSq_posPower_one_sub_I_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.hsNormSq_posPower_one_sub_I_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two positive semidefinite complex matrices A and B of the same dimension and every real t, ||A^(1 - i t) - B^(1 - i t)||_HS^2 <= (1 + t^2) ||A - B||_HS^2. Transforming into the eigenbases of A and B reduces the matrix difference to a weighted sum over eigenvalue pairs bounded by the scalar Lipschitz inequality.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.gram_power_transport`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.hsNormSq`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.hsNormSq_posPower_one_sub_I_le`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.norm_scalarPosPower_sub_le`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.posPower`
- Truth anchor: `D5/S3/Quantum/Recovery/TwirledThreshold/ComplexPosPower.scalarPosPower`
- Dependency: [D5/S3/Quantum/Recovery/SpectralTransposeRecovery](../SpectralTransposeRecovery.md)

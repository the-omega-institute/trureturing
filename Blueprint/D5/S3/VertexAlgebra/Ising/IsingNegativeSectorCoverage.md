# Ising Coverage of the Negative Twisted Sector

## Abstract

Unshifted energy grades and Ising cyclic coverage of the actual negative twisted sector.

Let D be lattice data with a unit Gram determinant proof hu. Write V₋ for paritySpace D hu (−1), the actual negative parity submodule of the twisted tensor carrier.

**Definition 1.1 (Total-energy grade).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The grade G(d) for an integer d is the inverse image in V₋ of the ambient actualTensorL0 eigenspace at d.

**Theorem 1.2 (Occupation number).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_eq_occupation`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_eq_occupation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At rank 24 and for d ≥ 2, G(d) is the inverse image in V₋ of actualGrade at occupation weight 2d − 3.

**Theorem 1.3 (Grades below two).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_eq_bot_of_lt_two`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_eq_bot_of_lt_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At rank 24, G(d) is zero for every integer d < 2.

**Theorem 1.4 (Finite grades).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_finite`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At rank 24, G(d) is finite dimensional for every integer d.

**Theorem 1.5 (Algebraic exhaustion).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.iSup_totalGrade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.iSup_totalGrade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At rank 24, the algebraic sum of G(d) over nonnegative integers d is all of V₋.

**Definition 1.6 (Odd Virasoro mode).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.negativeMode`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.negativeMode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a charge a and a complex parameter s, take coefficient n + 1 of the actual norm-four fixed source on the negative parity slice.

**Theorem 1.7 (Total-energy shift).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.negativeMode_mem_totalGrade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.negativeMode_mem_totalGrade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the real Gram matrix is positive definite, D has rank 24 and no norm-two charges, B(a,a) = 4, and s² = 1. Mode n sends G(e) to G(e − n) for all integers n and e.

**Theorem 1.8 (Cyclic coverage of V₋).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.exists_finite_sum_cyclic_negative`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.exists_finite_sum_cyclic_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the real Gram matrix is positive definite, D has rank 24 and no norm-two charges, B(a,a) = 4, and s² = 1. Every vector of V₋ is a finitely supported sum indexed by highest-weight vectors in nonnegative integer grades with highest weights 0, 1/2, or 1/16. Each summand lies in the cyclic submodule of its generator for this axis. The inherited adjoint law is supplied by `D5/S3/VertexAlgebra/HalfFock/NormFourAxisAdjoint.ising_mode_adjoint`.

## References

- Truth anchor: `D5/S3/VertexAlgebra/HalfFock/NormFourAxisAdjoint.ising_mode_adjoint`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.exists_finite_sum_cyclic_negative`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.iSup_totalGrade`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.negativeMode`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.negativeMode_mem_totalGrade`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_eq_bot_of_lt_two`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_eq_occupation`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingNegativeSectorCoverage.totalGrade_finite`
- Dependency: [D5/S3/VertexAlgebra/HalfFock/NormFourAxisAdjoint](../HalfFock/NormFourAxisAdjoint.md)
- Dependency: [D5/S3/VertexAlgebra/Ising/IsingGradedSplitting](IsingGradedSplitting.md)
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/Orbifold/FixedSourceIsingEnergy](../TwistedGround/Orbifold/FixedSourceIsingEnergy.md)

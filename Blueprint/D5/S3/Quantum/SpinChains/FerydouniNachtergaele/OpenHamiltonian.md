# The spin-one pair projector

## Abstract

The spin-one pair projector

**Theorem 1.1 (The spin-one pair projector).**

Lean statement: `D5/S3/Quantum/SpinChains/FerydouniNachtergaele/OpenHamiltonian.pairCasimir_two_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/SpinChains/FerydouniNachtergaele/OpenHamiltonian.pairCasimir_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ladder cross terms transfer one unit of magnetic weight between sites, conserving the total. The swap preserves the same sectors, and the singlet has support only at total weight zero. There the ladder connects the zero-zero basis vector to the two opposite-weight vectors, whose singlet coefficients have the opposite sign. The swap exchanges the two opposite-weight vectors. Combining these actions gives 6I − 4P₁ − 6P₀.

The two-site Casimir belongs to the tensor product of two spin-one spaces in magnetic order −1, 0, 1. Its eigenvalue-two space is exactly the fixed space of the antisymmetric projection, which is the total-spin-one summand.

## References

- Truth anchor: `D5/S3/Quantum/SpinChains/FerydouniNachtergaele/OpenHamiltonian.pairCasimir_two_iff`
- Dependency: [D5/S3/Quantum/SpinChains/FerydouniNachtergaele/InsertionEstimate](InsertionEstimate.md)

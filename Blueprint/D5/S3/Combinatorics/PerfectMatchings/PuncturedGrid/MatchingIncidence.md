# Incidence and nullity for primal and dual assignments

## Abstract

The switch-vector kernels agree with the restricted grid spaces, and dual nullity zero controls both square incidence matrices.

**Theorem 1.1 (Primal switch kernel and even edges).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hPrimal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hPrimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every square label set S at z and every supported primal reference on the complementary labels, there exists an equivalence from the kernel of its binary incidence map with primalAlternate to EvenEdgesOn on the complement of S. The kernel coordinates are the coefficients of the corresponding primal edge labels.

**Theorem 1.2 (Dual switch kernel and grounded potentials).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hDual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hDual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every square label set S at z and every supported dual reference on S, there exists an equivalence from the kernel of its binary incidence map with dualAlternate to HoleFacePotentialKernel S z. The square endpoint matrix and its transpose have kernels of the same dimension. Extending a right-kernel vector by zero at the hole identifies that kernel with the grounded potential space.

**Theorem 1.3 (Dual nullity zero and an invertible binary minor).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hDualDet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hDualDet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every square label set S and bijective enumerations of its labels and the remaining faces by the finite face index type, dualNullity S is zero exactly when the determinant of the entrywise reduction of GroundedGram's groundedMinor modulo two is nonzero.

**Theorem 1.4 (Dual nullity zero forces a constant primal kernel).**

Lean statement: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hPrimalConstant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hPrimalConstant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a square label set S, take any bijective row and face enumerations for the dual minor and any bijection from the primal vertices to the complementary labels for the primal matrix. If dualNullity S is zero, every binary vector killed by that primal matrix takes the same value at all primal vertices. The nonzero determinant gives a supported dual bijection by dualSupported_of_det. Equality of the transpose kernel dimensions then transfers the primal nullity to the right kernel.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hDual`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hDualDet`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hPrimal`
- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingIncidence.hPrimalConstant`
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence](FiberCongruence.md)
- Dependency: [D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridExactness](GridExactness.md)

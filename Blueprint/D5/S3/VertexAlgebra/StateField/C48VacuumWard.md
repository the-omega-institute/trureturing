# Vacuum Ward pairings at central charge 48

## Abstract

Vacuum Ward pairings at central charge 48

Write L_r for the conformal state's mode at index r+1. A vacuum word applies creation modes to the vacuum, with list entries recording the negatives of their indices. A positive word applies the modes in the order listed.

**Theorem 1.1 (Commuting a positive word through a primary iterate).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.positiveWord_on_primary_iterate`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWard.positiveWord_on_primary_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the primary commutator on the iterate and that positive Virasoro modes kill its right-hand state b. Applying a list of positive modes to a_j b shifts j by the sum of the indices and multiplies by the product of the successive commutator coefficients. Each step at current index j contributes (r+1)(h−1)−j for a state a of weight parameter h and updates j to r+j.

**Theorem 1.2 (Projected vacuum pairing from the top mode).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.projected_vacuum_pairing_of_top`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWard.projected_vacuum_pairing_of_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For homogeneous a and b of weights h and k, assume the positive-mode primary commutator L_r(a_j b) − a_j(L_r b) = ((r+1)(h−1)−j) a_(r+j) b and L_r b = 0 for every r > 0 and every j. Let the linear map fix the vacuum and commute with the positive modes. If grade zero is the normalized vacuum line and the form is symmetric, the projected vacuum pairing is the prescribed top scalar B(a_(h+k−1) b, 1) times the coefficient from the positive word. The list has positive indices and their sum plus the starting mode index is h+k−1.

**Theorem 1.3 (The signed odd-primary top pairing).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.projected_vacuum_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWard.projected_vacuum_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The projected pairing assumes the same grading, form and linear map, with the positive-mode primary commutator L_r(a_j b) − a_j(L_r b) = ((r+1)(h−1)−j) a_(r+j) b and L_r b = 0 for every r > 0 and every j. Under the odd-primary adjoint for a, the top scalar is the negative of the pairing of b with a_(h−k−1) applied to the vacuum.

**Theorem 1.4 (The vacuum Gram recurrence).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.vacuumGram_eq_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWard.vacuumGram_eq_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume B(1, 1) = 1, the vacuum adjoint identity B(1, L_(-r) x) = B(L_r 1, x), and the Virasoro commutator at central charge 48. The integer recurrence computes the vacuum matrix element B(1, positiveWord(P)(vacuumWord(Q))) for arbitrary acting list P and creating list Q with entries greater than one. Full Virasoro adjointness identifies this matrix element with B(vacuumWord(P), vacuumWord(Q)). Commuting a mode through the word gives the passed-mode, commutator and central terms. The empty acting list reads out the coefficient of the empty creating word.

**Theorem 1.5 (Homogeneity of a vacuum word).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.vacuumWord_mem_grade`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48VacuumWard.vacuumWord_mem_grade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the conformal state has weight two and the vacuum has weight zero, the vacuum word belongs to the grade given by the sum of its list entries.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.positiveWord_on_primary_iterate`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.projected_vacuum_pairing`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.projected_vacuum_pairing_of_top`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.vacuumGram_eq_pairing`
- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48VacuumWard.vacuumWord_mem_grade`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48LowerPairTrace](C48LowerPairTrace.md)

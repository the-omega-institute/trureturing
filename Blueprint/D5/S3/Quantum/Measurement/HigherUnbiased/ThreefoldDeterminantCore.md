# Determinant rigidity of three-fold unbiased measurements

## Abstract

ThreefoldDeterminantCore

The actual normalized triangular overlap words of Designolle–Farkas three-fold unbiased measurements have integer holonomy imbalance. This module kernel-checks the determinant cube, rectangular completeness, irrational-phase obstruction, Hermitian involution spectral trace/determinant, actual frame-compression even-rank theorem for n at least five, and four-outcome modular congruence. Rupawalla section 8 is credited for the prior four-outcome rank-two phase method. The paper-level minority-projection argument excluding odd ranks three, five and seven at n=4 and the simultaneous global frame gauge remain written-level; the native module does not claim full higher-order existence classification.

**Definition 1.1 (cube pos).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubePos`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubePos` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integer sum of the four even vertices of the outcome cube.

**Definition 1.2 (cube neg).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubeNeg`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubeNeg` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integer sum of the four odd vertices of the outcome cube.

**Definition 1.3 (cube diff).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubeDiff`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubeDiff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Alternating eight-vertex integer outcome difference.

**Definition 1.4 (triangle).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual square product of three normalized edge overlap matrices.

**Theorem 1.5 (det triangle).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.det_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.det_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplicativity of the determinant in the real three-edge order.

**Theorem 1.6 (determinant cube identity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.determinant_cube_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.determinant_cube_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All pair-dependent determinant factors cancel in the alternating eight-vertex identity.

**Theorem 1.7 (determinant cube zpow).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.determinant_cube_zpow`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.determinant_cube_zpow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual integer determinant powers give an exact unit phase on the alternating cube.

**Theorem 1.8 (centered cube sum).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing over all three primed outcome indices leaves n cubed times the chosen entry by line-sum cancellation.

**Theorem 1.9 (centered cube zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A centered cube array with zero alternating difference vanishes pointwise.

**Theorem 1.10 (centered cube mod six).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_mod_six`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_mod_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At four outcomes the same finite averaging modulo six forces every integer value to be divisible by three.

**Theorem 1.11 (integral phase pair).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.integral_phase_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.integral_phase_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero integer unit power forces both the phase and its inverse to be algebraic integers.

**Theorem 1.12 (large phase infinite).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.large_phase_infinite`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.large_phase_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n at least five the literal quadratic phase condition cannot have finite multiplicative order, by rational algebraic integrality.

**Theorem 1.13 (actual large phase balance).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_large_phase_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_large_phase_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual three-edge matrix determinant powers and centered lines force zero phase imbalance at n at least five.

**Definition 1.14 (edge).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.edge`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.edge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar-normalized overlap of two rectangular actual isometry frames.

**Theorem 1.15 (sum triangle middle).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.sum_triangle_middle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.sum_triangle_middle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Completeness of the middle frame gives the exact scalar times the collapsed selected pair word.

**Theorem 1.16 (sum triangle middle unbiased).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.sum_triangle_middle_unbiased`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.sum_triangle_middle_unbiased` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual pair compression and nonzero normalization give the scalar identity middle sum.

**Theorem 1.17 (triangle trace cycle).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_trace_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_trace_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Ordinary matrix trace is invariant under cyclic rotation of the three factors.

**Theorem 1.18 (actual triangle trace lines).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_trace_lines`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_trace_lines` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual complete frame and pair compression hypotheses give all three scalar conditional trace sums.

**Theorem 1.19 (centered imbalance of trace lines).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_imbalance_of_trace_lines`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_imbalance_of_trace_lines` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nonzero imaginary trace scale transfers all three matrix trace sums to centered integer lines.

**Definition 1.20 (from involution).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fromInvolution`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fromInvolution` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Normalized holonomy as real scalar identity plus imaginary scalar times a Hermitian involution.

**Theorem 1.21 (hermitian involution eigenvalue).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.hermitian_involution_eigenvalue`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.hermitian_involution_eigenvalue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual Hermitian spectral theorem sends an involution to eigenvalues plus or minus one.

**Definition 1.22 (positive multiplicity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.positiveMultiplicity`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.positiveMultiplicity` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Number of actual Hermitian eigenvalues equal to plus one.

**Definition 1.23 (spectral imbalance).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Twice the positive multiplicity minus the full rank.

**Theorem 1.24 (involution imbalance even).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involution_imbalance_even`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involution_imbalance_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero multiplicity imbalance forces the rank to be even.

**Theorem 1.25 (involution diagonalized).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involution_diagonalized`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involution_diagonalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual Hermitian eigenvector unitary diagonalizes the normalized phase word.

**Definition 1.26 (signed eigenvalue).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.signedEigenvalue`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.signedEigenvalue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integral sign attached to a Hermitian involution eigenvalue.

**Theorem 1.27 (signed eigenvalue sum).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.signedEigenvalue_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.signedEigenvalue_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum of integral eigenvalue signs equals the multiplicity imbalance.

**Theorem 1.28 (eigenvalue eq signed).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.eigenvalue_eq_signed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.eigenvalue_eq_signed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal eigenvalue of the Hermitian involution equals the corresponding integral sign.

**Theorem 1.29 (triangle trace of involution).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_trace_of_involution`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_trace_of_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The imaginary trace of the normalized word is exactly the spectral imbalance times the imaginary scale.

**Theorem 1.30 (triangle det of involution).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_det_of_involution`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_det_of_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual diagonalized determinant equals the normalized phase raised to the signed multiplicity difference.

**Definition 1.31 (involution of triangle).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involutionOfTriangle`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involutionOfTriangle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Recover the Hermitian candidate from the normalized triangle by scalar subtraction and division.

**Theorem 1.32 (from involution of triangle).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.from_involution_of_triangle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.from_involution_of_triangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual inverse normalization reconstructs the given matrix.

**Theorem 1.33 (actual triangle hermitian).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_hermitian`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_hermitian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar Hermitian-part condition implies the recovered matrix is Hermitian.

**Theorem 1.34 (actual triangle involution).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_involution`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_involution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The true unitary and Hermitian-part conditions imply the recovered matrix squares to identity.

**Theorem 1.35 (actual phase equation).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_phase_equation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_phase_equation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual trigonometric algebraic normalization yields the rational quadratic condition on the phase.

**Theorem 1.36 (actual threefold even rank).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_threefold_even_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_threefold_even_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete frame data and actual triangle spectral identities force even common rank, all determinants one and imaginary traces zero.

**Definition 1.37 (four phase).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal complex order-six phase for four selected outcomes.

**Theorem 1.38 (four phase cube).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_cube`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cube of the four-outcome phase is minus one.

**Theorem 1.39 (four phase sq ne one).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_sq_ne_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_sq_ne_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its square is not one.

**Theorem 1.40 (four phase order six).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_order_six`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_order_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual multiplicative order is six.

**Theorem 1.41 (four phase zpow div six).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_zpow_div_six`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_zpow_div_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every integer exponent returning the order-six phase to one is divisible by six.

**Theorem 1.42 (actual four phase congruence).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_four_phase_congruence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_four_phase_congruence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Determinant phase arrays from actual edge matrices and centered lines have imbalance divisible by three.

**Theorem 1.43 (spectral imbalance bounds).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The imbalance lies between minus the rank and the rank.

**Theorem 1.44 (spectral imbalance mod two).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance_mod_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance_mod_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The spectral imbalance has the same parity as the full rank.

**Theorem 1.45 (divisible three small even balance).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.divisible_three_small_even_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.divisible_three_small_even_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At rank two or four, divisibility by three forces zero imbalance.

**Theorem 1.46 (divisible three small odd imbalance).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.divisible_three_small_odd_imbalance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.divisible_three_small_odd_imbalance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At ranks three, five and seven, the only possible imbalances are plus or minus three.

**Theorem 1.47 (actual edge unitary).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_edge_unitary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_edge_unitary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal pair compression yields the normalized overlap unitary relation.

**Theorem 1.48 (actual triangle unitary).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_unitary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_unitary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of three actual normalized unitary overlaps is unitary.

**Theorem 1.49 (triangle normalized word).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_normalized_word`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_normalized_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact factor of normalization in the complete triangular rectangular frame word.

**Theorem 1.50 (actual triangle hpart).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_hpart`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_hpart` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal selected triple compression gives the actual normalized Hermitian-part condition.

**Theorem 1.51 (actual threefold even rank from compressions).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_threefold_even_rank_from_compressions`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_threefold_even_rank_from_compressions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

End-to-end parity obstruction from complete frame isometries, literal pair compressions and the selected triple compression at the actual scale.

**Theorem 1.52 (actual triangle balanced multiplicity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_balanced_multiplicity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_balanced_multiplicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Vanishing imaginary trace of an actual unitary triangle with scalar Hermitian part forces precisely half of its involution eigenvalues to be positive.

**Theorem 1.53 (actual four spectral congruence).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_four_spectral_congruence`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_four_spectral_congruence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual four-outcome unitary triangles and real trace lines produce triple eigenvalue imbalance divisible by three.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_edge_unitary`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_four_phase_congruence`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_four_spectral_congruence`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_large_phase_balance`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_phase_equation`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_threefold_even_rank`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_threefold_even_rank_from_compressions`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_balanced_multiplicity`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_hermitian`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_hpart`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_involution`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_trace_lines`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.actual_triangle_unitary`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_mod_six`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_cube_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.centered_imbalance_of_trace_lines`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubeDiff`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubeNeg`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.cubePos`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.det_triangle`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.determinant_cube_identity`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.determinant_cube_zpow`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.divisible_three_small_even_balance`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.divisible_three_small_odd_imbalance`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.edge`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.eigenvalue_eq_signed`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_cube`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_order_six`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_sq_ne_one`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fourPhase_zpow_div_six`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.fromInvolution`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.from_involution_of_triangle`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.hermitian_involution_eigenvalue`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.integral_phase_pair`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involutionOfTriangle`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involution_diagonalized`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.involution_imbalance_even`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.large_phase_infinite`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.positiveMultiplicity`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.signedEigenvalue`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.signedEigenvalue_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance_bounds`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.spectralImbalance_mod_two`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.sum_triangle_middle`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.sum_triangle_middle_unbiased`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_det_of_involution`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_normalized_word`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_trace_cycle`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ThreefoldDeterminantCore.triangle_trace_of_involution`

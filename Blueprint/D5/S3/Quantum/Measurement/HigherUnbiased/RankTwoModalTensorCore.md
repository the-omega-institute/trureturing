# Rank-two modal tensor and component kernels

## Abstract

RankTwoModalTensorCore

Kernel-checked real contrast tensor products, closed component kernels with integral single cell cardinalities and ingredients for pair divisibility, literal quaternionic fourth-cycle equations, and six-outcome parity. This supports the signed shared-axis obstruction in RankTwoModalCore. Actual complex rank-two quaternionic gauge and simultaneous real SVD are written-level inputs.

**Definition 1.1 (ContrastBasis).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.ContrastBasis`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.ContrastBasis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Real orthonormal contrast columns with explicit completeness.

**Definition 1.2 (tensor).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal coefficient of the pointwise product of two contrast columns.

**Theorem 1.3 (tensor swap₁₂).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap12`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap12` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

tensor swap₁₂.

**Theorem 1.4 (tensor swap₂₃).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap23`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap23` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

tensor swap₂₃.

**Theorem 1.5 (tensor swap₁₃).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap13`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap13` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

tensor swap₁₃.

**Theorem 1.6 (tensor reconstruct).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Completeness reconstructs the literal pointwise product.

**Theorem 1.7 (tensor trace zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_trace_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_trace_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum of traced centered product operators vanishes.

**Definition 1.8 (dot).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Real dot product of literal three-coordinate axes.

**Definition 1.9 (modal).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual modal entry vector with two real contrast bases.

**Theorem 1.10 (modal contract).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_contract`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_contract` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Orthogonal projection of an actual modal row recovers one signed mode.

**Theorem 1.11 (dot double contract).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_double_contract`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_double_contract` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Bilinear contraction of actual three-coordinate vectors.

**Theorem 1.12 (modal pair project).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_pair_project`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_pair_project` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual projected dot of two incident modal entries, with shared outcome row.

**Theorem 1.13 (modal transpose).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_transpose`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_transpose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transposing the real modal entry swaps its physical coordinate bases.

**Theorem 1.14 (dot comm).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_comm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_comm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

dot comm.

**Theorem 1.15 (fourth dot tensor).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.fourth_dot_tensor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.fourth_dot_tensor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual three-outcome fourth dot identity yields its three-mode tensor equation.

**Theorem 1.16 (repeated rotation determinant).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_rotation_determinant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_rotation_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scalar determinant of the three repeated-mode equations in quaternion coordinates.

**Theorem 1.17 (repeated linear zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_linear_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_linear_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All three repeated coefficients vanish if the relative rotation determinant is nonzero.

**Theorem 1.18 (two color path zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.two_color_path_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.two_color_path_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A two-color path forces all three distinct modal multiplication coefficients to vanish.

**Definition 1.19 (SquareSeparated).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.SquareSeparated`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.SquareSeparated` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Across a selected component, all literal repeated cross coefficients vanish.

**Definition 1.20 (ProductClosed).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.ProductClosed`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.ProductClosed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

All centered parts of products of selected columns stay inside the selected set.

**Theorem 1.21 (component flat).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.component_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.component_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A square-separated component has constant sum of squared columns.

**Theorem 1.22 (closed reconstruct).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.closed_reconstruct`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.closed_reconstruct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal products reconstruct within a closed selected component.

**Definition 1.23 (componentKernel).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.componentKernel`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.componentKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Reproducing kernel of the constants plus a selected real contrast component.

**Theorem 1.24 (kernel eigen).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_eigen`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_eigen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pointwise multiplication in a closed component gives the kernel eigenrelation.

**Theorem 1.25 (kernel row sum).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_row_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_row_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Row mass of the component kernel is one.

**Theorem 1.26 (component card divides).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.component_card_divides`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.component_card_divides` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A square-separated closed nonzero component has an integral cell size.

**Theorem 1.27 (no five component).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.no_five_component`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.no_five_component` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No proper nonempty literal square-separated closed component exists at prime five.

**Definition 1.28 (quaternionProductReal).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternionProductReal`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternionProductReal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal real component of the product of two quaternions with scalar parts s,t.

**Definition 1.29 (imagNeg).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imagNeg`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imagNeg` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Quaternion conjugation negates its three-coordinate imaginary part.

**Theorem 1.30 (dot neg right).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_neg_right`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_neg_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

dot neg right.

**Theorem 1.31 (dot neg left).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_neg_left`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_neg_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

dot neg left.

**Theorem 1.32 (quaternion fourth real).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternion_fourth_real`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternion_fourth_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three real reversed-cycle pairs of the literal quaternionic overlap products.

**Theorem 1.33 (quaternion fourth tensor).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternion_fourth_tensor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternion_fourth_tensor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The projected tensor equation follows from literal quaternionic cycle real parts.

**Theorem 1.34 (repeated tensor system).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_tensor_system`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_tensor_system` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual repeated-mode equations obtained from the literal tensor projection.

**Theorem 1.35 (repeated tensor zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_tensor_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_tensor_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonzero relative rotation minor kills all three literal repeated tensor coefficients.

**Theorem 1.36 (mixed tensor of square zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.mixed_tensor_of_square_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.mixed_tensor_of_square_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Polarization of literal square coefficients inside any rotated equal-axis mode group.

**Definition 1.37 (imaginaryKStarProduct).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryKStarProduct`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryKStarProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Third imaginary component of the literal product of x with conjugate y.

**Definition 1.38 (imaginaryIStarProduct).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryIStarProduct`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryIStarProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

First imaginary component of the literal product of x with conjugate y.

**Definition 1.39 (imaginaryJStarProduct).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryJStarProduct`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryJStarProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Second imaginary component of the literal product of x with conjugate y.

**Theorem 1.40 (imaginary left component sums).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginary_left_component_sums`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginary_left_component_sums` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Vanishing imaginary components of a literal quaternionic row Gram give commuting real component products.

**Theorem 1.41 (kernel entry flat).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_entry_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_entry_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero component kernel entry equals its constant diagonal.

**Theorem 1.42 (kernel outside zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_outside_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_outside_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel annihilates an outside contrast column.

**Theorem 1.43 (kernel six card two).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_six_card_two`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_six_card_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At six positions a closed two-mode kernel has exactly two nonzero points in each row.

**Theorem 1.44 (kernel outside square).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_outside_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_outside_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At six positions the square of any outside column projects to its constant part.

**Theorem 1.45 (six outside flat).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.six_outside_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.six_outside_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A closed two-mode six-outcome component forces every outside contrast square to 1/6.

**Definition 1.46 (sign).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.sign`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.sign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integer sign attached to a Boolean position.

**Definition 1.47 (bit).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.bit`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.bit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integer indicator of a Boolean position.

**Theorem 1.48 (sign eq bit).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.sign_eq_bit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.sign_eq_bit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

sign eq bit.

**Theorem 1.49 (balanced sign no orthogonal).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.balanced_sign_no_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.balanced_sign_no_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two balanced length-six sign columns cannot be orthogonal.

**Theorem 1.50 (six two component no go).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.six_two_component_no_go`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.six_two_component_no_go` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two outside contrasts from a closed two-mode six-outcome chart give the exact parity contradiction.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.ContrastBasis`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.ProductClosed`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.SquareSeparated`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.balanced_sign_no_orthogonal`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.bit`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.closed_reconstruct`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.componentKernel`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.component_card_divides`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.component_flat`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_comm`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_double_contract`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_neg_left`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.dot_neg_right`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.fourth_dot_tensor`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imagNeg`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryIStarProduct`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryJStarProduct`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginaryKStarProduct`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.imaginary_left_component_sums`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_eigen`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_entry_flat`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_outside_square`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_outside_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_row_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.kernel_six_card_two`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.mixed_tensor_of_square_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_contract`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_pair_project`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.modal_transpose`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.no_five_component`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternionProductReal`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternion_fourth_real`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.quaternion_fourth_tensor`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_linear_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_rotation_determinant`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_tensor_system`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.repeated_tensor_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.sign`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.sign_eq_bit`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.six_outside_flat`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.six_two_component_no_go`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_reconstruct`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap12`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap13`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_swap23`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.tensor_trace_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/RankTwoModalTensorCore.two_color_path_zero`

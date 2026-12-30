# Literal normalized fourth-frame residue Jacobian and critical determinant

## Abstract

KramersExtensionCriticalJacobian

**Theorem 1.1 (Exact cyclic residual first-order coefficient).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.cyclic_residual_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.cyclic_residual_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual three-cycle cross autocorrelation of an affine real row update has exactly its displayed constant, linear and quadratic terms.

**Theorem 1.2 (Actual first relative quaternion component transports the tangent).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.relative_first_tangent_update`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.relative_first_tangent_update` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed actual quaternion row and variable row right tangent, protected firstRelative of the affine update equals the affine update using the relative row right tangent.

**Theorem 1.3 (Actual second relative quaternion component transports the tangent).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.relative_second_tangent_update`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.relative_second_tangent_update` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same exact component multiplication law holds for protected secondRelative; no independent phase choice is introduced.

**Theorem 1.4 (Four actual quaternion extension residuals have the stated linear coefficient).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extension_residual_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extension_residual_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact relative-update identities and cyclic expansions compose to give the literal four complex residual first-order coefficient and its quadratic remainder.

**Theorem 1.5 (Common right-circle tangent leaves the actual extension derivative unchanged).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionLinear_gauge_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionLinear_gauge_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding one real scalar to all three axial right tangent entries changes neither actual own nor relative derivative; both component phase signs are included.

**Theorem 1.6 (Non-gauge tangent kernel is equivalent to a nonzero normalized slice kernel).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extension_nongauge_kernel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extension_nongauge_kernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the zeroth axial tangent from all axial entries to impose t(0)=0 while preserving the actual residue derivative. Non-gauge means some axial difference or transverse tangent is nonzero.

**Theorem 1.7 (Each actual Jacobian column is its unit-coordinate residue tangent).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real eight-by-eight matrix is built from the actual derivative on the normalized eight-coordinate slice; each entry is its literal corresponding unit-coordinate response.

**Theorem 1.8 (Actual matrix action equals the normalized residue derivative).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_mulVec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_mulVec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real matrix multiplication on the eight actual coordinates exactly equals the normalized physical extension residual first-order coefficient, with real/imaginary row ordering fixed.

**Theorem 1.9 (One actual determinant detects precisely a non-gauge tangent kernel).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_det_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_det_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact coordinate packing and unpacking, the real linearity of the literal residue derivative, actual matrix action, and the pinned matrix singular-kernel equivalence prove that determinant zero of the normalized Jacobian is equivalent to a non-gauge nine-variable extension tangent kernel. The physical smooth right-circle quotient and compactness/IFT argument implying a critical quartet if any all-independent one exists remain separately written. This does not assert singularity for every actual quaternionic quartet or unrestricted complex MUB6 absence.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.cyclic_residual_expansion`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_det_zero_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_entry`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionJacobian_mulVec`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extensionLinear_gauge_shift`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extension_nongauge_kernel_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.extension_residual_expansion`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.relative_first_tangent_update`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersExtensionCriticalJacobian.relative_second_tangent_update`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation](../KramersCommonPhaseAutocorrelation.md)

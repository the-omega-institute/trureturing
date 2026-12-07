# Transport between laboratory vertex frames

## Abstract

The four-by-four laboratory matrix first applies the native gate and then the throat. It maps the signed columns of each vertex frame to the signed columns of the next one.

**Theorem 1.1 (Orthogonality of the native beat).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each of the 64 addresses the transpose of its complete beat matrix multiplied by the matrix equals the identity. The image columns are an orthonormal frame up to signs and permutation.

**Theorem 1.2 (Trace under the native action).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_trace`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation by the complete beat preserves the trace of every real four-by-four matrix. Cyclicity of the trace reduces this to orthogonality.

**Theorem 1.3 (Products under the native action).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each native address the action on a product of two arbitrary real matrices equals the product of their images, since the intervening transpose and beat multiply to the identity.

**Theorem 1.4 (Normalized squaring commutes with transport).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_squareNormalize`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_squareNormalize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying trace-normalized matrix squaring after a native beat gives the beat applied to the trace-normalized square. The formula uses the same inverse scalar as the matrix update, also when the trace of the square vanishes.

**Theorem 1.5 (Dephasing in the transported frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_dephase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_dephase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every real retention parameter, dephasing the conjugated matrix in the permuted frame equals conjugating the matrix dephased in the original frame. The four rank-one axis projectors are permuted because changing a column sign leaves its projector fixed.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_dephase`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_mul`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_orthogonal`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_squareNormalize`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame.act_trace`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw](NativeFrameLaw.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix](PhysicalMatrix.md)

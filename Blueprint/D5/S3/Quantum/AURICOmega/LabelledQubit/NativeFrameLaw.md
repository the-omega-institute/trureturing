# The native action on the three vertex frames

## Abstract

Eight signed quaternion vertices form each of the three frames. Every bilateral gate permutes these frames, and the throat exchanges the two half-integer frames. Reading the inverse of the accumulated permutation at the axis frame gives the acting row.

**Theorem 1.1 (Frame permutation of a bilateral gate).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gate_frame_image`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gate_frame_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The image of all eight signed vertices of any frame under a given bilateral gate is the entire signed vertex set of the frame selected by its permutation.

**Theorem 1.2 (Adding the throat).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.beat_frame_image`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.beat_frame_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying the gate and then the throat transports each signed frame by the composite permutation.

**Theorem 1.3 (Transport along a finite gate word).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.product_frame_image`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.product_frame_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The chronological action of any finite list carries the full signed vertex set of the initial frame onto the frame selected by the product permutation.

**Theorem 1.4 (Updating the inverse frame).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.productPerm_append_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.productPerm_append_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After adjoining a new gate at the end of a word, its inverse beat acts first in the inverse permutation, followed by the inverse product for the old word.

**Theorem 1.5 (Coordinates of a bilateral gate).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gateMatrix_mulVec_coord`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gateMatrix_mulVec_coord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational quaternion, multiplying its coordinate vector by the native gate matrix gives the coordinates of the bilateral action.

**Theorem 1.6 (Coordinates of a complete beat).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.beatMatrix_mulVec_coord`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.beatMatrix_mulVec_coord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the same vector by the throat matrix times the gate matrix gives the coordinates after the bilateral action and the throat.

**Theorem 1.7 (The three inverse fibres).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gate_axis_preimage_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gate_axis_preimage_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Among the 64 addresses the preimage of the axis under the gate permutation is the axis for 32 addresses. Each of the two half-integer frames occurs for 16.

**Theorem 1.8 (Counting the next acting row).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.conditional_row_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.conditional_row_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any prescribed inverse frame permutation, a fresh beat selects the previous acting row for 32 addresses and each other row for 16. The throat fixes the axis frame.

**Theorem 1.9 (Probability of one transition).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.conditional_rowWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.conditional_rowWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dividing the address count for a specified next row by 64 gives the row transition weight from the previous acting row.

**Theorem 1.10 (Cylinder probabilities).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.prefixMass_eq_rowLaw`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.prefixMass_eq_rowLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any prior permutation and any length, recursion over the 64 fresh addresses assigns a prescribed finite row word its cylinder probability under the conditional row law. The empty word has mass one.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.beatMatrix_mulVec_coord`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.beat_frame_image`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.conditional_rowWeight`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.conditional_row_count`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gateMatrix_mulVec_coord`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gate_axis_preimage_count`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gate_frame_image`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.prefixMass_eq_rowLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.productPerm_append_symm`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.product_frame_image`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity](../Klein64TwoSheetPurity.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw](RowLaw.md)

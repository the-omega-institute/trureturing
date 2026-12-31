# Actual binary cut and witness chart reconstruction

## Abstract

OrthostochasticCutReconstruction

**Theorem 1.1 (Exact real sign encoding).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_signBit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_signBit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The binary encoding of a literal positive or negative real sign decodes to the original sign.

**Theorem 1.2 (Multiplication is binary addition).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_add`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual product of two real relative signs is represented exactly by addition modulo two.

**Theorem 1.3 (Faithful binary sign decoding).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The binary-to-real sign map is injective.

**Theorem 1.4 (Zero defect means equal real parities).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.rectangleDefect_zero_iff_real_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.rectangleDefect_zero_iff_real_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rectangle bit is zero exactly when the two decoded actual local relative parities agree.

**Theorem 1.5 (Actual cut triangle-product vanishing).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.triangle_cartesian_defect_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.triangle_cartesian_defect_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The binary sum on the nine rectangles of any two locally witnessed triangles is identically zero.

**Theorem 1.6 (Forced remaining row-witness bits).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reconstruct_row_bit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reconstruct_row_bit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalization at coordinate zero yields the precise reconstruction equation for each nonreference row pair from the anchor bits and three rectangle defects.

**Theorem 1.7 (Forced column-witness bits).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reconstruct_column_bit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reconstruct_column_bit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A normalized column-witness bit follows from the corresponding reference-row relative parity and defect.

**Theorem 1.8 (Literal real witnesses give the actual support bits).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.actual_real_signs_defect_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.actual_real_signs_defect_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Encoding actual real signs as bits produces defect zero if and only if their literal relative parities agree.

**Theorem 1.9 (Fourth row triangle is the basis sum).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.fourth_row_triangle_syndrome`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.fourth_row_triangle_syndrome` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every actual finite support, the fourth-row triangle-product syndrome equals the binary sum of the first three.

**Theorem 1.10 (Fourth column triangle is the basis sum).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.fourth_col_triangle_syndrome`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.fourth_col_triangle_syndrome` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The transpose basis relation likewise holds for every actual finite support.

**Theorem 1.11 (Nine syndrome checks suffice).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.nine_triangle_syndromes_suffice`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.nine_triangle_syndromes_suffice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The nine Cartesian products of the three reference-vertex triangles determine the complete sixteen triangle-product conditions.

**Theorem 1.12 (Anchor signs and defects determine normalized witnesses).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.witness_system_determined_by_anchor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.witness_system_determined_by_anchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same rectangle defects and the same nine relative anchor choices, both full normalized witness systems agree on all increasing pairs.

**Theorem 1.13 (Literal support tables satisfy every syndrome).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.finiteSupport_triangle_syndromes_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.finiteSupport_triangle_syndromes_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual ordered six-by-six pair-indexed support extracted from witnesses satisfies the triangle-product conditions tested in the classifier.

**Theorem 1.14 (Exactly 512 reference charts).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reference_anchor_chart_count`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reference_anchor_chart_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal finite type of three-by-three binary anchor choices has cardinality 512, computed arithmetically in Lean.

**Theorem 1.15 (Finite support and anchor chart are injective data).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.support_and_chart_determine_witness_system`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.support_and_chart_determine_witness_system` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of the actual six-by-six support tables and three-by-three anchor charts implies equality of the complete normalized local witness bits. This verifies chart-loop coverage, not the external enumeration counts.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.actual_real_signs_defect_zero_iff`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_add`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_injective`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.bitSign_signBit`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.finiteSupport_triangle_syndromes_zero`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.fourth_col_triangle_syndrome`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.fourth_row_triangle_syndrome`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.nine_triangle_syndromes_suffice`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reconstruct_column_bit`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reconstruct_row_bit`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.rectangleDefect_zero_iff_real_parity`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.reference_anchor_chart_count`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.support_and_chart_determine_witness_system`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.triangle_cartesian_defect_zero`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction.witness_system_determined_by_anchor`

# Strict laboratory Bell gap for a finite Pell history

## Abstract

The readout starts from the fixed trace-one Pell seed and uses one retention throughout the native history.

**Theorem 1.1 (A positive gap for all histories below full retention).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each fixed retention below one, the trace weight in the Bell kernel bounds the nonempty histories. The empty history has score 14/5. The smaller of those two gaps applies to all finite histories.

**Theorem 1.2 (Strict gap for each history on the closed retention interval).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_lt_endpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_lt_endpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With full retention, the absolute score has a rational value. The Bell spectral endpoint is irrational. Each finite history therefore has strict inequality at full retention as well.

**Theorem 1.3 (Sharp laboratory bound at full retention).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.full_retention_score_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.full_retention_score_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At full retention, every native history stays in a finite orbit of trace-one rank-one projectors. Their Bell scores have absolute value at most 14/5. The empty history attains that value.

**Theorem 1.4 (Weighted trace of the Bell endpoint compression).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.bellEndpoint_weighted_compression`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.bellEndpoint_weighted_compression` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let B be the fixed laboratory Bell matrix, K its kernel projector, and L = 2√2. For a real s with s² = 1, set E = (I − K + (s/L)B)/2, T = I − E, and D = T diag(E) T, where diag(E) keeps the diagonal in laboratory coordinates. Then tr((I − (s/L)B) D²) = 7/32.

**Theorem 1.5 (An exact projective equation for the squared-score threshold).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_sq_eq_threshold_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_sq_eq_threshold_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix one real retention c with 0 ≤ c ≤ 1 for the entire finite chronological list of native addresses in Fin 64. The list may be empty and may repeat addresses. Use the fixed laboratory seed wwᵀ/10 with w = (2, 1, 1, −2)ᵀ and the fixed reader B = E₀₂ + E₂₁ + E₂₀ − E₁₂ in zero-based settings.

Start the real matrix fold at X = wwᵀ. For each next address g, set A = 2·beatMatrix(g), first form Y = AXAᵀ, then pinch to Q = cY + (1 − c)diag(Y), and set X = QQ by matrix multiplication. At the end put T = tr(X) and N = tr(XB). The native squared score equals 196/25 if and only if 25N² − 196T² = 0.

At each prefix, the projective trace T is nonzero and the normalized state is X/T. The gate scaling and pinch homogeneity give the factor (4T)² after squaring. The trace-one invariant in the normalized fold ensures its squared output has nonzero trace before normalization. The readout is then N/T, so the equivalence follows by clearing the squared denominator.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.bellEndpoint_weighted_compression`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.full_retention_score_bound`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_gap`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_lt_endpoint`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryBellGap.score_sq_eq_threshold_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/LaboratoryFrame](../LabelledQubit/LaboratoryFrame.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/PhysicalMatrix](../LabelledQubit/PhysicalMatrix.md)
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/Klein64NineMatrixSquare](Klein64NineMatrixSquare.md)
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/LaboratoryKernelWeight](LaboratoryKernelWeight.md)
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap](PellBellReadoutCap.md)
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryTransport](PellLaboratoryTransport.md)
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellRelativeMinusCap](PellRelativeMinusCap.md)

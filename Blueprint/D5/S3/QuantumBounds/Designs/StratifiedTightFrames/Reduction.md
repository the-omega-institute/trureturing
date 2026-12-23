# Stratified Tight Frames Reduction

## Abstract

Fixed-layer Naimark complementation and real-to-complex Gram preservation.

**Definition 1.1 (normalizedProjection).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.normalizedProjection`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.normalizedProjection` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A projected coordinate vector scaled by the reciprocal square root of its projection energy.

**Theorem 1.2 (isUNTF_normalizedProjection).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isUNTF_normalizedProjection`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isUNTF_normalizedProjection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive uniform diagonal of a projection yields a normalized frame for its range.

**Theorem 1.3 (naimarkFromProjection).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.naimarkFromProjection`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.naimarkFromProjection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every basis vector has squared projection norm a with 0 < a < 1, the normalized projections onto the subspace and its orthogonal complement are vector UNTFs. The complement multiplies off-diagonal inner products by −a/(1 − a).

**Definition 1.4 (complexify).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.complexify`

*Formalization.* `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.complexify` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Include each real coefficient in the complex numbers.

**Theorem 1.5 (isUNTF_complexify).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isUNTF_complexify`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isUNTF_complexify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complexification preserves the two synthesis equations.

**Theorem 1.6 (sqGram_complexify).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.sqGram_complexify`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.sqGram_complexify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complexification preserves each squared absolute Gram entry.

**Theorem 1.7 (isSUNTF_complexify).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isSUNTF_complexify`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isSUNTF_complexify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complexification preserves stratification and the indexed layer count.

**Theorem 1.8 (exists_realNaimarkComplement).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realNaimarkComplement`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realNaimarkComplement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < D < N, a real D-by-N UNTF matrix has a real (N − D)-by-N UNTF complement whose squared off-diagonal Gram entries are scaled by (D/(N − D))².

**Theorem 1.9 (exists_realSUNTF_complement).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realSUNTF_complement`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realSUNTF_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < D < N, a real SUNTF stack in dimension D has a real complement in dimension N − D with the same layers and labels. Each distinct pair in each layer obeys the squared scaling (D/(N − D))² and the new averages equal the Welch value in dimension N − D.

**Theorem 1.10 (exists_realSUNTF_iff_complement).**

Lean statement: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realSUNTF_iff_complement`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realSUNTF_iff_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < D < N and any fixed layer count R, real SUNTF existence in dimension D is equivalent to existence in dimension N − D with the same N labels and R layers.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.complexify`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realNaimarkComplement`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realSUNTF_complement`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.exists_realSUNTF_iff_complement`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isSUNTF_complexify`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isUNTF_complexify`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.isUNTF_normalizedProjection`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.naimarkFromProjection`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.normalizedProjection`
- Truth anchor: `D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Reduction.sqGram_complexify`
- Dependency: [D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Basic](Basic.md)

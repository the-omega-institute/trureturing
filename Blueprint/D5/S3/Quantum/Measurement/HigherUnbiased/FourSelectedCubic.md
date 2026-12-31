# Four-selected-projector cubics and actual omitted-outcome reduction

## Abstract

Exact noncommutative selected-sum cubic identities for the four-setting three-outcome physical-gap proof.

The exact degree-three SOS certificate for the four-setting, three-outcome Designolle–Farkas parameter supplies a universal lower bound at the largest root of the four-selected-projector cubic divided by four. The independently reviewed physical-gap proof uses actual pair-MUM projection compressions and the omitted-outcome cubic transition to force impossible three-outcome triple unbiasedness. The native algebra module checks these precise identities in an arbitrary associative rational algebra, so in particular for the actual projection operators in the tracial representation. The SOS Grams, positivity, limiting dual functionals and dimension-independent strict physical gap remain separately verified by exact arithmetic and written analysis; no hierarchy upper bound is claimed.

**Definition 1.1 (Four-selected-outcome cubic).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.fourCubic`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.fourCubic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The normalized degree-three polynomial for four selected projections with three outcomes.

**Definition 1.2 (Three-selected-outcome cubic).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic`

*Formalization.* `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The normalized degree-three polynomial for three selected projections with three outcomes.

**Theorem 1.3 (Compression of the selected triple).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.selectedTriple_compression`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.selectedTriple_compression` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the three actual one-third pair-MUM compression identities.

**Theorem 1.4 (Square sum over the omitted three-outcome setting).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_square_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_square_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand each noncommutative square; use idempotence and completeness of the omitted projections.

**Theorem 1.5 (Cube sum over the omitted three-outcome setting).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_cube_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_cube_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand each ordered cube and use both idempotence and the actual selected-triple compression.

**Theorem 1.6 (Exact transition from four to three selected projections).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_fourCubic_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_fourCubic_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combine the three-outcome square, cube and linear sum identities with the exact rational polynomial constants.

**Theorem 1.7 (Actual anchor compression of the triple cubic).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic_anchor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic_anchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the cubic in the noncommutative algebra and reduce all six pair-MUM compressions.

**Theorem 1.8 (Vanishing triple cubic implies the triple anticommutator identity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic_zero_anchor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic_zero_anchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substitute the cubic-zero identity into the actual anchor compression and eliminate the scalar difference.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.fourCubic`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_cube_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_fourCubic_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.omitted_square_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.selectedTriple_compression`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic_anchor`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/FourSelectedCubic.threeCubic_zero_anchor`

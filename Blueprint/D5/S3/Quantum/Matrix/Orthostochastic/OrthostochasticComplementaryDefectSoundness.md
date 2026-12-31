# Soundness of complementary defect graph filters

## Abstract

OrthostochasticComplementaryDefectSoundness

**Theorem 1.1 (Complementary matching values from zero vertex sums).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.complementary_edge_values_of_vertex_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.complementary_edge_values_of_vertex_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a literal six-edge weighted complete graph on four vertices, zero sums incident to every vertex force equal values on complementary edges and a zero sum of the three matching values.

**Theorem 1.2 (Zero anchored defect yields an actual signed balance).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.anchor_defect_zero_implies_balance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.anchor_defect_zero_implies_balance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an actual positive anchor product and a genuine row balance, the signed weighted defect factors exactly as the difference of the two inner products. If this defect sum vanishes, the column-derived signs give another genuine balance.

**Theorem 1.3 (Unique normalized row witness forces local agreement).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.unique_row_witness_zero_defect_agreement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.unique_row_witness_zero_defect_agreement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an actual positive four-by-four magnitude matrix, zero anchored signed defect on a uniquely normalized row pair forces equality of the column-derived signs with its row witness. This supplies the unique-witness support implication used in the finite classification.

**Theorem 1.4 (Complementary support mismatch forces a second genuine local witness).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.complementary_support_mismatch_forces_second_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.complementary_support_mismatch_forces_second_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the complementary edge has no incident sign defect at the anchor and the actual matching signed sums coincide, a remaining sign discrepancy on the other row pair constructs two distinct normalized real sign vectors satisfying its actual finite radical balance. This is the soundness statement for forcing a multiply-balanced graph edge from a support mismatch.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.anchor_defect_zero_implies_balance`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.complementary_edge_values_of_vertex_zero`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.complementary_support_mismatch_forces_second_witness`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness.unique_row_witness_zero_defect_agreement`

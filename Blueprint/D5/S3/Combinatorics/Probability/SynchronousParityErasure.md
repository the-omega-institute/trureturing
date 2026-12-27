# Exact literal joint parity observation

## Abstract

Synchronous parity erasure and overlapping readouts

**Theorem 1.1 (Row-dependent missing bits preserve the entire overlapping readout).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_missing_row_joint_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_missing_row_joint_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite raw sample sets, if each raw row misses a block across every face using it, choose that block independently for the row. The involutive panel flip preserves every projected input label and hence every literal intersection token, while swapping the actual protected even and odd product weights. The complete joint output laws are identical.

**Theorem 1.2 (A token-dependent missing bit is a common-panel fibre involution).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_missing_token_flip`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_missing_token_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a shared nonempty panel, a bit absent from all nonempty output faces can be flipped in all raw rows simultaneously. Nonempty face projections remain unchanged; empty faces remain empty because common flips preserve equality of any two projected labels.

**Theorem 1.3 (Nondiagnostic complete output masses agree exactly).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_nondiagnostic_joint_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_nondiagnostic_joint_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complete token is nondiagnostic if the nonempty face outputs fail to cover all active blocks. Selecting a missing block and summing via the panel permutation equates its actual even and odd joint probability masses, including arbitrary overlapping faces.

**Theorem 1.4 (A covered diagnostic raw row is identified by the complete token).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.diagnostic_row_identified`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.diagnostic_row_identified` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the same complete literal token has a nonempty covering collection of faces touching a specified raw row, every panel in that fibre agrees on that entire row. No reconstruction of other raw rows is assumed.

**Theorem 1.5 (Covering same-panel diagnosis is exactly a constant raw panel).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_diagnostic_iff_constant`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_diagnostic_iff_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the union of the synchronous face menu covers all blocks, nonempty faces cover all blocks exactly when every raw row equals the reference row. The equivalence holds at every positive panel horizon.

**Theorem 1.6 (Each covered constant-panel token has exactly one raw preimage).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_constant_token_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_constant_token_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The diagnostic row identification theorem applies to every row of a synchronous panel. Consequently the constant-panel token has a single raw tuple in its fibre, with actual mass the input word mass raised to the raw panel cardinality.

**Theorem 1.7 (Any fully covered raw row yields unequal parity laws).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_covered_row_joint_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_covered_row_joint_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary partially overlapping sample sets, the all-zero constant panel produces a token which identifies the specified covered row. The even law assigns it positive probability, whereas every odd panel within its fibre has zero product weight.

**Theorem 1.8 (Exact arbitrary-overlap joint identifiability criterion).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_joint_eq_iff_missing_rows`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_joint_eq_iff_missing_rows` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two protected parity laws induce equal complete joint observations if and only if every raw row misses a block across all channels using that row. The proof combines the actual row-wise flip fibre equality and the covered-row exclusive witness. It is not a claim of erasure equivalence under partial overlaps.

**Theorem 1.9 (Exact diagnostic reveal masses for both parities).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_diagnostic_mass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_diagnostic_mass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing the distinct constant-panel token masses on a covering synchronous menu yields (2 divided by the binary cube cardinality) raised to panel cardinality minus one in both parity laws. This consumes protected parity normalization and the exact raw fibre power.

**Theorem 1.10 (Exact total variation of the full joint output distribution).**

Lean statement: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_joint_total_variation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_joint_total_variation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On covering common panels, the constant-panel label map is injective; every token outside its image either is nondiagnostic with equal fibre masses or cannot occur. On the image each exclusive parity mass is the exact power. Summing the absolute differences over all dependent complete output tuples and dividing by two yields the diagnostic probability. Independent-group Blackwell equivalence, repeated minimax guessing, and overlap non-erasure counterexamples remain separate written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.diagnostic_row_identified`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_covered_row_joint_ne`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_joint_eq_iff_missing_rows`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.overlapping_missing_row_joint_eq`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_constant_token_mass`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_diagnostic_iff_constant`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_diagnostic_mass`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_joint_total_variation`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_missing_token_flip`
- Truth anchor: `D5/S3/Combinatorics/Probability/SynchronousParityErasure.synchronous_nondiagnostic_joint_eq`
- Dependency: [D5/S3/Combinatorics/Probability/ParityBlockObservation](ParityBlockObservation.md)

# Binary perfect-match conflicts reduce exactly to Boolean pair clauses

## Abstract

Binary perfect-match conflicts reduce exactly to Boolean pair clauses

The characteristic-two elliptic-spread extension criterion uses actual quotient-direction pair matchings. When q is two, anchoring one of three directions leaves exactly two at every other member. This native module checks the arbitrary-index exact reduction and reconstruction, conditional on the inverse perfect-match maps supplied by the separate geometric proof. It does not claim a native SCC decision theorem or the arbitrary-field holonomy count.

**Theorem 1.1 (The two residual choices exclude the anchor conflict).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_avoids`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_avoids` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Decode selects one of the two unexcluded directions.

**Theorem 1.2 (Every residual direction has a Boolean encoding).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_complete`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_complete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exhaust the two possible residual directions.

**Theorem 1.3 (Boolean encodings are unique).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two residual choices are distinct.

**Theorem 1.4 (Boolean clauses characterize every forbidden residual pair).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.clauses_iff_pairwise`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.clauses_iff_pairwise` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A clause is violated precisely when both chosen residual directions conflict.

**Theorem 1.5 (Anchor-compatible full assignment iff residual clauses).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.anchor_clauses_iff_proper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.anchor_clauses_iff_proper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All anchor edges are handled by exclusion and inverse consistency.

**Theorem 1.6 (Exact existence equivalence and reconstruction).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.proper_iff_anchor_boolean`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.proper_iff_anchor_boolean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A full compatible assignment exists exactly when one anchor color admits a Boolean solution.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.anchor_clauses_iff_proper`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.clauses_iff_pairwise`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_avoids`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_complete`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.decode_injective`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/BinarySpreadAnchor.proper_iff_anchor_boolean`

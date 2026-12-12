# Sound best-response upper bounds by replaying proposed finite search trees.

## Abstract

Sound best-response upper bounds by replaying proposed finite search trees.

**Definition 1.1 (Rows).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.Rows`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.Rows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A list of Alice rows, each with candidate destinations whose entries are Bob input and required destination pairs.

**Definition 1.2 (bestResponse).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.bestResponse`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.bestResponse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the maximum number of compatible hits per Alice row against a fixed Bob table.

**Theorem 1.3 (le_rowMax).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.le_rowMax`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.le_rowMax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every member weight is bounded by the maximum weight on its row.

**Theorem 1.4 (sum_le_of_mem).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.sum_le_of_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.sum_le_of_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pointwise inequalities on list members imply the corresponding sum inequality.

**Definition 1.5 (Hint).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.Hint`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.Hint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A proposed finite search tree. A missing child is checked as a leaf.

**Definition 1.6 (replay).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.replay`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.replay` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Check all allowed Bob destinations at each proposed split. Every leaf must satisfy the sum of the row maxima bound.

**Theorem 1.7 (replay_sound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.replay_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.replay_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any lawful Boolean equality, any permitted Bob table, any replay fuel and rows, a successful replay bounds the best-response count by the supplied budget.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.Hint`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.Rows`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.bestResponse`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.le_rowMax`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.replay`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.replay_sound`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.sum_le_of_mem`

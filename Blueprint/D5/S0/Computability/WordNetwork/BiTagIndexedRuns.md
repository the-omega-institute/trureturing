# Indexed blocks of the bi-tag tape

## Abstract

Indexed tape blocks preserve the complete bi-tag load and every finite word-network run.

The cursor pairs explicit runs with an index into a finite block sequence. When the explicit prefix is empty, it opens only the current block. The index records the remaining sequence without allocating its blocks.

**Theorem 1.1 (Consuming an indexed cell).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_pop`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_pop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reading and consuming the first cell returns the head and tail of the complete expanded list. A represented blank is a cell and advances the cursor. An exhausted cursor has no first cell.

**Theorem 1.2 (The reversed prefix of the production list).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_rulePrefix`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_rulePrefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The final single-letter rule list becomes the first rule list after reversing the production side. Its indexed representation begins with three separators and generates the letter blocks in increasing order, keeping their intervening separators.

**Theorem 1.3 (Both indexed initial lists).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_load`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_load` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the left the spacers precede the reversed production blocks. The mixed part uses quotient and remainder to select an original tag and letter. On the right the two input letter lists surround the tag block. The complete expansion gives the original initial state and both sides.

**Theorem 1.4 (Agreement at every finite fuel budget).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_run`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same table selects each transition from the scanned cell. Each move reads or writes only the required cells. A finite execution therefore agrees after expansion on exhaustion, fault, and the decision and complete tape at halt.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_load`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_pop`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_rulePrefix`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagIndexedRuns.expand_run`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagCompressedTape](BiTagCompressedTape.md)

# The concrete bi-tag source and its clockwise rules

## Abstract

The actual bi-tag step realizes clockwise execution on inputs admitted by the loader.

The encoded input stores the finite production table itself and the nonempty head-relative word of a clockwise configuration. A working tag refers to its table row. The terminal rule uses the final tag.

**Theorem 1.1 (The actual source step realizes the table rules).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSourceAdapter.source_rules`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSourceAdapter.source_rules` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every numbered clockwise table, the actual bi-tag source step satisfies its rotation, production and terminal rules. A working tag selects the table row, whereas the terminal tag yields the complete terminal word.

**Theorem 1.2 (The initial clockwise word has a valid source loading).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSourceAdapter.admitted_input`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSourceAdapter.admitted_input` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any configuration and finite table, the translation has at least two tags, a nonempty word after the tag, and a successful initial load equal to the tape loader. Decoding the right tape of that load gives an empty prefix, the original current state and the original head-relative ring.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSourceAdapter.admitted_input`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSourceAdapter.source_rules`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagClockwise](BiTagClockwise.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagSource](BiTagSource.md)

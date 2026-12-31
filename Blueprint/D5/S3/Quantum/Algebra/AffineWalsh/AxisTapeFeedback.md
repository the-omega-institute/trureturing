# Driving the private head from recoded instructions

## Abstract

Recoded instruction words drive write, move, halt and state feedback on the same axis.

Place the high and low base-four digits on the two halves of axis zero. The fixed core receives the recoded current state and the scanned symbol. The next-state output goes straight back to the register. The low opcode digit supplies the write symbol. Its high digit selects stay, left, right or halt. A valid halt has low digit zero or one and next state zero. The low digit gives the decision. A continuing instruction needs a next state below six.

Composition and halfword exchange expose the two local digits. The four-element-field expression one plus the cube of the difference gives a one on equality and zero otherwise. The fixed circuit multiplies equality signals for joint conditions and adds disjoint signals.

**Theorem 1.1 (The state fault takes priority over a malformed action).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.action_fault_priority`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.action_fault_priority` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every triple of same-axis current, next and opcode digit pairs, an invalid current state raises fault digit one. For a valid current state the circuit raises digit two on a malformed emitted instruction and zero on a legal instruction. The O1 latch gives fault priority over halt or write. A previously latched lane retains its register and whole tape.

**Theorem 1.2 (Every row drives the reference tape action).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.step_matches_tick`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.step_matches_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every one of the six states and every tape whose current scan is a four-symbol word, one edge gives the same action as the reference table. The continuing case preserves the full split tape of the reference next configuration and feeds its recoded next state back into the register. At state five on blank, the two words are zero and one hundred ninety-three. The halt latches true with the input register and entire tape unchanged. A malformed symbol away from the head does not affect this comparison.

**Theorem 1.3 (The projected scan cannot report all symbol faults).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.bare_scan_no_fault_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.bare_scan_no_fault_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use state zero, an empty left list and a single cell in the right list. The two cell words are zero and four. O1 exposes scan modulo four, so the entire current input assignment is equal in the two cases. The reference table continues on zero and reports a symbol fault on four. No deterministic readout of those input words agrees with both. On the valid four-symbol tape domain the initial scan and every preserved scan agree with the reference input.

The gate counts concern the fixed directed circuit with shared subexpressions. The recoded core uses 364 compositions and 241 halfword exchanges. The action stage uses 83 compositions and 38 halfword exchanges. In sequence the computational depth is bounded by 66 and the schedule needs at most 19 live nonconstant words, counting a just-produced word before releasing its last-use inputs. The private tape supplies one scan and commits at most one write-and-move operation per edge. The gate count leaves the loader and numerical terminal readout as separate obligations.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.action_fault_priority`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.bare_scan_no_fault_readout`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeFeedback.step_matches_tick`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisTapeModel](AxisTapeModel.md)

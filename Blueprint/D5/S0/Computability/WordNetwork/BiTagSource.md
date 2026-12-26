# Bi-tag source steps and the two-sided initial tape

## Abstract

A bi-tag step uses its production table, and the initial right tape determines its dataword.

**Theorem 1.1 (Source steps).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSource.source_step_spec`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSource.source_step_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A leading letter moves to the end. A leading terminal tag returns the present dataword. A leading nonterminal tag and the letter after it are consumed, and the table's one- or two-letter production and new tag are appended in order. Every continuing configuration retains the table, the spacer count, and at least one letter.

**Theorem 1.2 (Domain of the two-sided loader).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSource.initial_spec`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSource.initial_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The restricted entry accepts exactly when there is a nonterminal production index. The input already contains a letter, so this means there are at least two tags. The head starts on the first encoded data symbol. The left list stores the production code and spacers, and the right list stores the encoded dataword. Zero spacers and an already terminal source word are permitted.

**Theorem 1.3 (Decoding the initial right tape).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagSource.decode_loaded`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagSource.decode_loaded` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The decoder reads only the right list and the two alphabet sizes. It removes the final b and reads each separator as the end of a run. A nonterminal tag can be combined with the following letter or occupy a final run of its own. The decoder recovers the tag and the two ordered letter lists, including for a one-tag alphabet. A post-execution tape needs a separate result observation.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSource.decode_loaded`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSource.initial_spec`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagSource.source_step_spec`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](Simulation.md)

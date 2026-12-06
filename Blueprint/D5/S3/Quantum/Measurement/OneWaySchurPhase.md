# A classical message for a two-path receiver

## Abstract

Which two-path Schur channels admit one-way implementation?

**Definition 1.1 (Joint matrix).**

Lean statement: `D5/S3/Quantum/Measurement/OneWaySchurPhase.Joint`

*Formalization.* `D5/S3/Quantum/Measurement/OneWaySchurPhase.Joint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Group the path basis by Bob's first or second path. Each receiver block has one row and column per Alice path.

**Definition 1.2 (Alice's observable marginal).**

Lean statement: `D5/S3/Quantum/Measurement/OneWaySchurPhase.aliceMarginal`

*Formalization.* `D5/S3/Quantum/Measurement/OneWaySchurPhase.aliceMarginal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Trace out Bob by adding the two receiver-diagonal blocks.

**Definition 1.3 (Independence from Bob's input).**

Lean statement: `D5/S3/Quantum/Measurement/OneWaySchurPhase.Semicausal`

*Formalization.* `D5/S3/Quantum/Measurement/OneWaySchurPhase.Semicausal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any two input matrices with equal Alice marginals, the outputs of entrywise multiplication by the symbol must also have equal Alice marginals.

**Definition 1.4 (An instrument and a classical message).**

Lean statement: `D5/S3/Quantum/Measurement/OneWaySchurPhase.Protocol`

*Formalization.* `D5/S3/Quantum/Measurement/OneWaySchurPhase.Protocol` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Alice applies a diagonal instrument. She sends the message index and discards a private Kraus index. The squared amplitudes sum to one for every Alice path. Bob assigns a unit phase to the message.

**Definition 1.5 (Local Kraus factors).**

Lean statement: `D5/S3/Quantum/Measurement/OneWaySchurPhase.kraus`

*Formalization.* `D5/S3/Quantum/Measurement/OneWaySchurPhase.kraus` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the first receiver block multiply Alice's diagonal amplitude by the reported phase. In the second block use Alice's amplitude alone.

**Definition 1.6 (Unconditional output).**

Lean statement: `D5/S3/Quantum/Measurement/OneWaySchurPhase.apply`

*Formalization.* `D5/S3/Quantum/Measurement/OneWaySchurPhase.apply` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the Kraus conjugations over both the reported messages and the discarded local outcomes.

**Theorem 1.7 (Finite exact implementation).**

Lean statement: `D5/S3/Quantum/Measurement/OneWaySchurPhase.one_way_iff_semicausal`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/OneWaySchurPhase.one_way_iff_semicausal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive unit-diagonal symbol, independence from Bob's input holds exactly when one such protocol realizes the entire channel. Its number of message values is at most twice the number of Alice paths. Equal diagonal blocks give two Gram factors related by a unitary. The unitary's finite spectrum gives phases and positive weights. Factoring each weight gives Alice's individual Kraus amplitudes. The converse follows because summing the diagonal receiver blocks cancels every feedback phase.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/OneWaySchurPhase.Joint`
- Truth anchor: `D5/S3/Quantum/Measurement/OneWaySchurPhase.Protocol`
- Truth anchor: `D5/S3/Quantum/Measurement/OneWaySchurPhase.Semicausal`
- Truth anchor: `D5/S3/Quantum/Measurement/OneWaySchurPhase.aliceMarginal`
- Truth anchor: `D5/S3/Quantum/Measurement/OneWaySchurPhase.apply`
- Truth anchor: `D5/S3/Quantum/Measurement/OneWaySchurPhase.kraus`
- Truth anchor: `D5/S3/Quantum/Measurement/OneWaySchurPhase.one_way_iff_semicausal`

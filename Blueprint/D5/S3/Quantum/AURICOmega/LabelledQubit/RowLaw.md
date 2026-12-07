# Law and empirical frequencies of the acting rows

## Abstract

Independent uniform four-valued innovations give the three-row path law, its finite-prefix probabilities, and simultaneous uniform empirical frequencies.

**Definition 1.1 (The acting-row law).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each prescribed previous row, push forward the independent uniform four-valued innovation law to the stream of acting rows. One innovation keeps the previous row and the other three reset to their respective rows. Coordinate zero records the first acting row after the prescribed previous row.

**Theorem 1.2 (The acting-row law is a probability measure).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.instIsProbabilityMeasureForallNatRowRowLaw`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.instIsProbabilityMeasureForallNatRowRowLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prescribed previous row, the measure on acting-row streams has total mass one. The innovation product is a probability measure and the acting-row map is measurable.

**Definition 1.3 (The row preceding a beat).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowBefore`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowBefore` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a prescribed previous row and an acting-row stream, the row before beat zero is the prescribed row. The row before beat n + 1 is acting-row coordinate n.

**Theorem 1.4 (One-step law against each prefix test).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_next`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_next` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix any prescribed previous row, target row, and natural time n. For any real-valued function g on length-n row prefixes, integrating g of the prefix times the indicator that coordinate n is the target equals integrating g of the prefix times the transition weight from the row before beat n to the target. Both integrals are over the acting-row law for the prescribed row.

**Theorem 1.5 (Probabilities of finite words).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any prescribed previous row, any row stream w, and any natural length n, the real measure of the paths whose first n coordinates equal w is the product of the transition weights for those n coordinates. Each factor uses the row before that beat in w, starting with the prescribed previous row. This gives one for the empty prefix.

**Definition 1.6 (Empirical row frequency).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowFrequency`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowFrequency` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any row stream, target row and natural n, count the matching rows among the first n acting rows and divide the real-valued count by n. At n = 0 the value is zero under Lean's real division.

**Theorem 1.7 (Frequency as an indicator average).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowFrequency_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowFrequency_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any stream, target and natural n, the empirical frequency equals the sum of the matching-row indicators over the first n coordinates divided by n.

**Theorem 1.8 (Uniform empirical frequencies almost surely).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_ae_frequency`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_ae_frequency` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prescribed previous row, on one event of full measure under its acting-row law, the empirical frequencies of all three target rows tend to one third.

Centering each row indicator by its one-step probability gives orthogonal increments. The second-moment estimate yields convergence along square times, and the bounded increments extend it to all times.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.instIsProbabilityMeasureForallNatRowRowLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowBefore`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowFrequency`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowFrequency_eq_sum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_ae_frequency`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_next`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/RowLaw.rowLaw_prefix`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics](Dynamics.md)

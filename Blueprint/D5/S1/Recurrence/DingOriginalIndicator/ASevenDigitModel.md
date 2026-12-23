# Digit coordinates of Ding’s modulus-seven indicator sequence

## Abstract

The published modulus-seven indicator recurrence has a sixteen-coordinate digit model.

**Definition 1.1 (Even digit matrix).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.evenDigit`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.evenDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For an active pair (u, v), the even child is (u, u + v). The divisible block retains its first entry. The initial coordinate is fixed.

**Definition 1.2 (Odd digit matrix).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.oddDigit`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.oddDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

An active pair becomes (u + v, v). If u + v is divisible by seven, the target stores u + v in the divisible block. The divisible block doubles its first entry. The initial coordinate enters the pair (1, 1).

**Definition 1.3 (Source digit coordinates).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The initial coordinate is one at index zero. At positive indices, the terms of Equation (10.1) occupy one of seven two-coordinate blocks or the divisible block. The active blocks store the consecutive pair (u, v) in order of the residue v/u modulo seven, from 0 to 6.

**Lemma 1.4 (Even transition).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every natural index, the even matrix sends the digit vector at that index to the vector at twice the index.

**Lemma 1.5 (Odd transition).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every natural index, the odd matrix sends the digit vector at that index to the vector at twice the index plus one.

**Definition 1.6 (Output row).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.output`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.output` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The row selects the seven active first entries and the divisible first entry.

**Lemma 1.7 (Readout of the source value).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_read`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The output row recovers the rational cast of every term of the original sequence.

## References

- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_even`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_odd`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.digitVector_read`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.evenDigit`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.oddDigit`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel.output`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/MahlerOrder](../DingDualIndicator/MahlerOrder.md)
- Dependency: [D5/S1/Recurrence/DingOriginalIndicator/Transcendence](Transcendence.md)

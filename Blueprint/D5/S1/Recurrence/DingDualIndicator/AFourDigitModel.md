# Digit coordinates of Ding’s modulus-four indicator sequence

## Abstract

The published modulus-four indicator recurrence has a twelve-coordinate digit model.

**Definition 1.1 (Original indicator recurrence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.aFour`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.aFour` (`✓ std3`).

*Citation.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The seeds are 0 and 1. The even term repeats the predecessor at half the index. The odd term at 2n + 1, for n positive, adds a₄(n) to a₄(n) when four divides a₄(n), and to a₄(n + 1) otherwise. https://arxiv.org/html/2612.17056v2#S10.E1

**Definition 1.2 (Even digit matrix).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.evenDigit`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.evenDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For an active pair (u, v), the even child is (u, u + v). The divisible block retains its first entry. The initial coordinate is fixed.

**Definition 1.3 (Odd digit matrix).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.oddDigit`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.oddDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

An active pair becomes (u + v, v). If u + v is divisible by four, the target stores u + v in the divisible block. The divisible block doubles its first entry. The initial coordinate enters the pair (1, 1).

**Definition 1.4 (Source digit coordinates).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The initial coordinate is one at index zero. Positive indices occupy one of five two-coordinate blocks or the single divisible block. The active residue pairs modulo four, up to multiplication by a unit, are (1, 0), (1, 1), (1, 2), (1, 3) and (2, 1).

**Lemma 1.5 (Even transition).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every natural index, the even matrix sends the digit vector at that index to the vector at twice the index.

**Lemma 1.6 (Odd transition).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every natural index, the odd matrix sends the digit vector at that index to the vector at twice the index plus one.

**Definition 1.7 (Output row).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.fullOutput`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.fullOutput` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The row selects the five active first entries and the divisible first entry.

**Lemma 1.8 (Readout of the source value).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_read`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The output row recovers the rational cast of every term of the original sequence.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.aFour`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_even`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_odd`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.digitVector_read`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.evenDigit`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.fullOutput`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFourDigitModel.oddDigit`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/MahlerOrder](MahlerOrder.md)

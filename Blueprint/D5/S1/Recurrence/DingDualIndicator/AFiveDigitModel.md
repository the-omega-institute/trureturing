# Digit coordinates of Ding’s modulus-five indicator sequence

## Abstract

The published modulus-five indicator recurrence has a twelve-coordinate digit model.

**Definition 1.1 (Original indicator recurrence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.aFive`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.aFive` (`✓ std3`).

*Citation.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The seeds are 0 and 1. The even term repeats the predecessor at half the index. The odd term at 2n + 1, for n positive, adds a₅(n) to a₅(n) when five divides a₅(n), and to a₅(n + 1) otherwise. https://arxiv.org/html/2612.17056v2#S10.E1

**Definition 1.2 (Even digit matrix).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.evenDigit`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.evenDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For an active pair (u, v), the even child is (u, u + v). The divisible block retains its first entry. The initial coordinate is fixed.

**Definition 1.3 (Odd digit matrix).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.oddDigit`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.oddDigit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

An active pair becomes (u + v, v). If u + v is divisible by five, the target stores u + v in the divisible block. The divisible block doubles its first entry. The initial coordinate enters the pair (1, 1).

**Definition 1.4 (Source digit coordinates).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The initial coordinate is one at index zero. Positive indices occupy one of five two-coordinate blocks or the single divisible block. The active blocks store the consecutive pair (u, v) in order of the residue v/u modulo five, from 0 to 4.

**Lemma 1.5 (First divisible positive index).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.first_freezing_index`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.first_freezing_index` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The first positive index with value divisible by five is 11, with value 5.

**Lemma 1.6 (Even transition).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every natural index, the even matrix sends the digit vector at that index to the vector at twice the index.

**Lemma 1.7 (Odd transition).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

For every natural index, the odd matrix sends the digit vector at that index to the vector at twice the index plus one.

**Definition 1.8 (Output row).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.output`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.output` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The row selects the five active first entries and the divisible first entry.

**Lemma 1.9 (Readout of the source value).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_read`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The output row recovers the rational cast of every term of the original sequence.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.aFive`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_even`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_odd`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.digitVector_read`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.evenDigit`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.first_freezing_index`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.oddDigit`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel.output`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/MahlerOrder](MahlerOrder.md)

# Digit coordinates of Ding’s modulus-six indicator sequence

## Abstract

Ding’s modulus-six indicator recurrence has a 24-coordinate digit model and three adjacent shift relations.

**Definition 1.1 (Original recurrence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.aSix`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.aSix` (`✓ std3`).

*Citation.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The initial terms are a₆(0) = 0 and a₆(1) = 1. For n ≥ 1 the even term a₆(2n) equals a₆(n). The odd term a₆(2n + 1) adds a₆(n) to a₆(n) when six divides a₆(n), and to a₆(n + 1) otherwise. https://arxiv.org/html/2612.17056v2#S10.E1

**Definition 1.2 (Source digit coordinates).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

An active pair stores both consecutive values in its residue block, with simultaneous negation identifying residues modulo six. The seed and the state where the first value is divisible by six each occupy one coordinate. The eleven active pairs are (1, 0) through (1, 5), (2, 1), (2, 3), (2, 5), (3, 1), and (3, 2).

**Lemma 1.3 (Even transition).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

At every natural index the even digit sends (u, v) to (u, u + v) in the active blocks. It fixes the seed and retains u in the divisible block.

**Lemma 1.4 (Odd transition).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The odd digit sends an active pair to (u + v, v). It retains just u + v when that value is divisible by six. It takes the seed to (1, 1) and doubles u in the divisible block.

**Lemma 1.5 (Readout).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_read`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_read` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The readout recovers a₆(n) for every n from the first entry of each active or divisible block. The seed contributes zero.

**Definition 1.6 (Digit pencil).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.transition`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.transition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The pencil T(x) is the even matrix plus x times the odd matrix.

**Definition 1.7 (Selector pencil).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selectors`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selectors` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The pencil H(x) is the left selector minus x times the right selector.

**Theorem 1.8 (Adjacent selector relation).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selector_adjacent`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selector_adjacent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The left selector of the state at n equals the right selector of the state at n − 1 for n ≥ 1. At zero the left selector vanishes.

The even step exchanges the two gcd-three parity classes on both sides of adjacency. The odd step matches the left selector after an odd digit with the right selector after an even digit. These products include the seed and transitions into and within the divisible block.

**Theorem 1.9 (Selector transport).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selector_transport`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selector_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Over every commutative ring, H(x)T(x) equals H(x²) with its last two rows interchanged. The two mixed digit products cancel, and the two remaining products permute the same pair of rows.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.aSix`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_even`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_odd`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.digitVector_read`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selector_adjacent`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selector_transport`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.selectors`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.transition`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/MahlerOrder](MahlerOrder.md)

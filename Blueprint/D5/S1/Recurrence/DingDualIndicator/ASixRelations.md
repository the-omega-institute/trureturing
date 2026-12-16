# Polynomial relations of the modulus-six digit series

## Abstract

Three adjacent selectors generate the polynomial relations of Ding’s modulus-six digit series.

**Lemma 1.1 (Coordinate recurrence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixRelations.W_recurrence`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixRelations.W_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The source digit expansions give W(x) = T(x)W(x²) coefficientwise.

**Lemma 1.2 (Three relations).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixRelations.selector_series`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixRelations.selector_series` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Adjacent selector agreement gives H(x)W(x) = 0.

**Theorem 1.3 (Generation at each positive dilation).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ASixRelations.polynomial_relations`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ASixRelations.polynomial_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The 45 selected coefficient tests have rank 45. Appending three unit rows at the right-selector pivot coefficients yields a square coefficient test of determinant 96 modulo 101. Subtracting a constant combination of the three selectors makes these pivot coefficients zero and proves completeness through degree one.

The identity H(x)T(x) = ΠH(x²) exchanges the latter two selector rows. A relation of degree at most D ≥ 2 gives two Cartier sections of degree at most floor((D + 1)/2). Recombining the sections and cancelling T, whose determinant is nonzero, proves completeness in every degree. Residue sections modulo any positive d yield the generators H(xᵈ) for W(xᵈ).

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixRelations.W_recurrence`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixRelations.polynomial_relations`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ASixRelations.selector_series`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder](AFourMahlerOrder.md)
- Dependency: [D5/S1/Recurrence/DingDualIndicator/ASixDigitModel](ASixDigitModel.md)

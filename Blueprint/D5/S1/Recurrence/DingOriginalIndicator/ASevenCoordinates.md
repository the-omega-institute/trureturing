# Series coordinates of the modulus-seven digit system

## Abstract

The sixteen modulus-seven series coordinates are polynomially independent.

**Definition 1.1 (Ordinary generating series).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.aSevenSeries`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.aSevenSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The coefficient at n is the rational cast of the original term a₇(n).

**Definition 1.2 (Coordinate generating series).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.coordinates`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.coordinates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Each power series has the corresponding entry of the digit vector as its coefficient.

**Definition 1.3 (Transition matrix).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.transition`

*Formalization.* `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.transition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The polynomial transition is M₀ + xM₁, formed from the two digit matrices.

**Theorem 1.4 (Independence in degrees zero and one).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.bounded_relation_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.bounded_relation_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

If a polynomial row of degree at most one annihilates the coordinate vector, all its coefficients vanish.

**Theorem 1.5 (Polynomial independence).**

Lean statement: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.independent_coordinates`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.independent_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Taking the ordinary generating series of each digit coordinate yields the vector V. The two digit equations give V(x) = (M₀ + xM₁)V(x²). The transition determinant at x = 2 is 87 modulo 101.

The degree-one coefficient test uses the sixteen series followed by their shifts by x. In the row order 0 through 20, 22, 23, 24, 26, 27, 32, 36, 37, 39, 44 and 48, the determinant is 79 modulo 101.

For a polynomial row relation of degree bound D > 1, multiply by the transition and take the even and odd sections. Each section gives a row relation of degree at most floor((D + 1)/2). The sections determine the product row. Since the transition has nonzero determinant, the finite coefficient test thus excludes all nonzero polynomial row relations.

## References

- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.aSevenSeries`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.bounded_relation_zero`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.coordinates`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.independent_coordinates`
- Truth anchor: `D5/S1/Recurrence/DingOriginalIndicator/ASevenCoordinates.transition`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates](../DingDualIndicator/AFiveCoordinates.md)
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder](../DingDualIndicator/AFourMahlerOrder.md)
- Dependency: [D5/S1/Recurrence/DingOriginalIndicator/ASevenDigitModel](ASevenDigitModel.md)

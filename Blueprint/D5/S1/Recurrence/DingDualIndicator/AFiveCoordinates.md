# Series coordinates of the modulus-five digit system

## Abstract

The twelve modulus-five series coordinates are polynomially independent.

**Definition 1.1 (Ordinary generating series).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.aFiveSeries`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.aFiveSeries` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The coefficient at n is the rational cast of the original term a₅(n).

**Definition 1.2 (Coordinate generating series).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.coordinates`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.coordinates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Each power series has the corresponding entry of the digit vector as its coefficient.

**Definition 1.3 (Transition matrix).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.transition`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.transition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

The polynomial transition is M₀ + xM₁, formed from the two digit matrices.

**Theorem 1.4 (Polynomial independence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.independent_coordinates`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.independent_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v2>.

*Commentary.*

Taking the ordinary generating series of each digit coordinate yields the vector V. The two digit equations give V(x) = (M₀ + xM₁)V(x²). The transition determinant at zero is 1.

The coefficient matrix in degrees zero and one uses the twelve series and their twelve shifts by x as columns. Its rows are 0 through 16, 18, 20, 21, 23, 24, 25 and 32. Its integer determinant is 976562500.

For a polynomial row relation of degree bound D > 1, multiply by the transition and take the even and odd sections. Each section gives a row relation of degree at most floor((D + 1)/2). The sections determine the product row. Since the transition has nonzero determinant, the finite coefficient test thus excludes all nonzero polynomial row relations.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.aFiveSeries`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.coordinates`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.independent_coordinates`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/AFiveCoordinates.transition`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/AFiveDigitModel](AFiveDigitModel.md)
- Dependency: [D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder](ATwoMahlerOrder.md)

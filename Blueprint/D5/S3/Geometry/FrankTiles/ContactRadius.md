# Uniform spectral bounds and their limit

## Abstract

Spectral estimates for the contact matrix and its all-orders convergence to three.

**Definition 1.1 (Radius of a real matrix).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactRadius.realRadius`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactRadius.realRadius` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Extend the real coefficients to the complex numbers, take the spectral radius and its real value.

**Definition 1.2 (Radius of the contact matrix).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Cast the folded forward contact counts to the reals and apply realRadius.

**Theorem 1.3 (Uniform lower spectral estimate).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every positive k and positive length n with 3^n ≤ M, the contact radius is at least 3·(2/3)^(1/n).

Normalize the reverse transition by three. Every row sum at depth n is at least 2/3. The row lower-radius inequality and Gelfand’s formula give the same lower bound for the radius of that power. Matrix power and scalar radius identities and transposition give the stated bound on the unnormalized forward radius. The proof reuses the row lower-radius and Gelfand results. `D5/S1/Digit/Infinite/ResetCodebookGrowth.row_lower_radius` and `D5/S1/Digit/Infinite/ResetCodebookOrder.gelfand`.

**Theorem 1.4 (A finite absorbing word).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactRadius.surviving_card_le`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactRadius.surviving_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For any k, length n and integer s with 1-3^n ≤ 2s ≤ 3^n-1, at most 3^n-1 input words survive. Balanced ternary expansion of s supplies one absorbing input word with digits only zero and minus one.

**Theorem 1.5 (Strict radius bound at each order).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_lt_three_all`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_lt_three_all` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

At any positive order take n so large that 3^n ≥ 2·floor(M/2)+1. The finite absorbing-word estimate bounds every normalized nth-power row sum by 1-3^(-n). The spectral radius of the normalized matrix is therefore below one. At order zero the empty core has radius zero.

**Theorem 1.6 (Radius tends to three).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For positive k, choose n = floor(log_3(3k+1)), which tends to infinity. The lower bound tends to three and the row bound gives a radius at most three. The squeeze proves convergence along all natural orders.

## References

- Truth anchor: `D5/S1/Digit/Infinite/ResetCodebookGrowth.row_lower_radius`
- Truth anchor: `D5/S1/Digit/Infinite/ResetCodebookOrder.gelfand`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_lower`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_lt_three_all`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius_tendsto`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactRadius.realRadius`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactRadius.surviving_card_le`
- Dependency: [D5/S1/Digit/Infinite/ResetCodebookGrowth](../../../S1/Digit/Infinite/ResetCodebookGrowth.md)
- Dependency: [D5/S3/Geometry/FrankTiles/ContactGraph](ContactGraph.md)

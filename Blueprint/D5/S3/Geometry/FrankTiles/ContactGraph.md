# Reverse survival and the forward contact matrix

## Abstract

The folded integer contact graph, edge-count identities, and surviving word counts.

**Definition 1.1 (Folded core size).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.size`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactGraph.size` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The state count is floor(M/2) for M = 3k+1.

**Definition 1.2 (Positive overlap heights).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.State`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactGraph.State` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

State k is Fin of the folded core size. The code i represents the integer displacement i+1.

**Definition 1.3 (State height).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.height`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactGraph.height` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The positive height of a state code i is its natural value plus one.

**Definition 1.4 (Positive signed representative).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.displacement`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactGraph.displacement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The representative displacement is the height of the state, cast to the integers.

**Definition 1.5 (Reverse count matrix).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.transition`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactGraph.transition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The row for a positive displacement and column for a positive target height counts input codes whose reverse update has that absolute displacement. A transition to zero contributes no entry.

**Theorem 1.6 (Powers count surviving word endpoints).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.powers_count_endpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.powers_count_endpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The (i,j) entry of the nth power of the reverse matrix is the number of length-n input words from displacement i+1 with terminal absolute displacement j+1. Sign swapping preserves multiplicities and the core range is invariant.

**Theorem 1.7 (Row sums count survival).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.power_row_sum_surviving`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.power_row_sum_surviving` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Summing the endpoint counts over positive heights counts exactly the words that have not reached zero at length n.

**Theorem 1.8 (One-step substochastic count).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.transition_row_sum_le_three`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.transition_row_sum_le_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Every reverse row has sum at most three because only three input codes are available.

**Theorem 1.9 (Uniform survival in matrix powers).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.power_row_sum_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.power_row_sum_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For positive n with 3^n ≤ M, every row sum of the nth reverse count-matrix power is at least 2·3^(n-1), using survivingInputs_card_ge.

**Definition 1.10 (The forward overlap contact count).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.contact`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactGraph.contact` (`✓ std3`).

*Citation.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The row of current height i and column of target height j counts ordered pairs of actual digits with |3i+a-b| = j. This is the entry convention of equation (6) after swapping signs and digit order. The positive heights range from 1 through floor(M/2).

**Definition 1.11 (Signed geometric recurrence).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.forwardDisplacement`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactGraph.forwardDisplacement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For signed displacement s and digit codes d,e the integer next state is 3s + digitValue(k,d) - digitValue(k,e). In a geometric path for x and x-s, d labels the latter and e labels the former.

**Theorem 1.12 (Exact pair count of the source graph).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.contact_apply_forward`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.contact_apply_forward` (`✓ std3`). ∎

*Citation.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Each contact entry counts the ordered pairs whose forward displacement has the target absolute height. This is the paper’s equation (6), using the absolute value to fold signs.

**Theorem 1.13 (Exact transposition of the two graphs).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.transition_eq_contact_transpose`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.transition_eq_contact_transpose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The unnormalized reverse count matrix is exactly the transpose of the forward contact matrix. Split by the two signs of the reverse target, use the unique matched digit, and swap ordered labels on the negative sign. No path multiplicity is lost.

**Theorem 1.14 (Survival in the paper’s orientation).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.contact_power_column_sum_surviving`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.contact_power_column_sum_surviving` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The column sums of the powers of the forward contact matrix count surviving reverse input words from the corresponding positive height. Dividing the reverse matrix by three makes the row sums survival probabilities.

**Theorem 1.15 (Nonempty positive-order core).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.size_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.size_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The folded core has positive size for every positive k.

**Definition 1.16 (Logarithmic block length).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength`

*Formalization.* `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The block length is the base-three logarithm of 3k+1 rounded down. It is the largest n satisfying 3^n ≤ M.

**Theorem 1.17 (Positive admissible length).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For positive k the selected block length is positive.

**Theorem 1.18 (Admissible base power).**

Lean statement: `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength_admissible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength_admissible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every natural k, three to the selected block length is at most M.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.State`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength_admissible`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.blockLength_pos`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.contact`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.contact_apply_forward`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.contact_power_column_sum_surviving`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.displacement`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.forwardDisplacement`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.height`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.power_row_sum_lower`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.power_row_sum_surviving`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.powers_count_endpoint`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.size`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.size_pos`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.transition`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.transition_eq_contact_transpose`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactGraph.transition_row_sum_le_three`
- Dependency: [D5/S3/Geometry/FrankTiles/DigitWords](DigitWords.md)

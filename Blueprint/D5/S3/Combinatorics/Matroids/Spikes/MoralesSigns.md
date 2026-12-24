# The alternating sign function on spike endpoints

## Abstract

Leg patterns determine signs on increasing lists and inversion parity extends them to ordered lists.

**Definition 1.1 (Signs on endpoint lists).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chiList`

*Formalization.* `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chiList` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Number the endpoints in order a₁, b₁, continuing through a₆, b₆. The sign for a list with distinct entries is its inversion parity times the sign of the increasing list. A repeated endpoint gives zero.

For a transversal, the masks 0, 15, 51 and 60 have sign zero. Otherwise take the sign of the sum of the alternating coefficients on selected second endpoints, assigning positive sign when this sum is zero. A list meeting five distinct legs uses the missing leg and the position of the second entry of the doubled leg to determine its sign. All other leg counts have sign zero.

**Theorem 1.2 (Every adjacent swap changes the sign).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chi_adjacent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chi_adjacent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any prefix, suffix and pair of endpoints, swapping the pair negates the sign. A repeated entry makes both signs zero. With distinct entries, sorting gives the same increasing list and the inversion count changes parity.

**Theorem 1.3 (Repeated endpoints have zero sign).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chi_repeated`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chi_repeated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every list with a repeated endpoint has sign zero. This gives the zero-sign case for a noninjective tuple in the basis correspondence.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chiList`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chi_adjacent`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSigns.chi_repeated`

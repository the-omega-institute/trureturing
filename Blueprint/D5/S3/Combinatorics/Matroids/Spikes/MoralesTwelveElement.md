# A twelve-element orientable matroid requiring characteristic two

## Abstract

Deleting the spike tip gives a rank-six witness for the size question.

**Theorem 1.1 (The two endpoint labelings give the same columns).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.columns_eq_orientation_columns`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.columns_eq_orientation_columns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matroid represents an endpoint by its leg index and its first or second endpoint flag. The sign function uses the interleaved order a₁, b₁, continuing through a₆, b₆. Under this bijection, the field columns of the two constructions agree in every coordinate.

**Theorem 1.2 (Exactly the bases have nonzero sign).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.chi_ne_zero_iff_isBase`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.chi_ne_zero_iff_isBase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an injective ordered six-tuple, the sign of the relabeled endpoints is nonzero exactly when its range is a basis of the column matroid. Apply `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.minor_support` to the relabeled tuple. The column equality identifies nonsingularity with independence of the actual endpoint columns, and rank six converts independence of six elements into the basis property.

**Theorem 1.3 (A rank-six witness on twelve elements).**

Lean statement: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.exists_twelve_element_rank_six_orientable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.exists_twelve_element_rank_six_orientable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Santiago Morales (2026). *Orientable matroids representable only in characteristic p*. DOI: [10.48550/arXiv.2612.14131](https://doi.org/10.48550/arXiv.2612.14131). URL: <https://arxiv.org/abs/2612.14131v1>.

*Commentary.*

There is a matroid M whose ground is the whole twelve-element endpoint type and whose rank is six. It admits a representation over the field of sixteen elements by columns with six coordinates, with independence matching on every subset of the ground as in `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents`.

There is an integer-valued sign on endpoint lists. On six-tuples it takes values in {−1, 0, 1} and is nonzero somewhere. Swapping adjacent entries of a length-six list negates its sign. For every six-tuple, including one with repeated entries, the sign is nonzero exactly when the range is an M-basis.

Given any ordered four-tuple, let p(y,z) be the sign after appending y, z. For every a, b, c, d the three products p(a,b)p(c,d), −p(a,c)p(b,d), and p(a,d)p(b,c) are all zero or contain both signs. This follows from `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.three_term` and gives the chirotope axiom.

For every field K and every K-module on an additive commutative group, any column representation of M in that module forces K to have characteristic two. The leg ranks recover a common tip direction and allow rescaling. The all-second basis and the four dependent transversals give the characteristic constraint of `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.ringChar_eq_two`.

The construction keeps the endpoint columns from Definition 2.7 and Section 3.1 of the cited paper. Orientability uses Definition 2.2. This witness gives an upper bound of twelve on the minimum ground size in Question 5.1.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.three_term`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.minor_support`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.ringChar_eq_two`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.chi_ne_zero_iff_isBase`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.columns_eq_orientation_columns`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement.exists_twelve_element_rank_six_orientable`
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate](MoralesCertificate.md)
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport](MoralesSupport.md)
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion](MoralesTipDeletion.md)

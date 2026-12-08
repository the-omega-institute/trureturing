# Octahedral Tucker lemma by parity

## Abstract

Odd labellings with fewer magnitudes than coordinates have a complementary comparable pair.

Under the assumption of no complementary comparable labels, order the labels of each full north chain by magnitude. Count incidences with positively alternating faces after removing one rank. Deletion parity counts alternating north chains. The missing-rank completion counts leave only the positively alternating equatorial faces modulo two.

Sign reversal pairs opposite full chains. The positive representative of each alternating pair gives a bijection to alternating north chains in the next lower dimension after restricting to the equator. The one-dimensional count starts the induction at one. In dimension d an alternating full chain needs d different magnitudes.

**Definition 1.1 (Vertex).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Vertex`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A nonempty consistent signed word, ordered by inclusion of signed positions.

**Definition 1.2 (Finite label).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.FiniteLabel`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.FiniteLabel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A zero-based magnitude from Fin m and a Boolean sign. The corresponding positive magnitude is the index plus one.

**Definition 1.3 (Labelling).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Labelling`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Labelling` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Assign one finite signed label to every vertex in the given dimension.

**Definition 1.4 (Opposite).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.opposite`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.opposite` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Preserve the magnitude and negate the sign.

**Theorem 1.5 (Opposite opposite).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.opposite_opposite`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.opposite_opposite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Taking the opposite label twice recovers the label.

**Definition 1.6 (Flip word).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.flipWord`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.flipWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Flip every sign in the finite signed set.

**Theorem 1.7 (Mem flip word).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.mem_flip_word`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.mem_flip_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Membership in the flipped word is equivalent to membership of the opposite signed position in the original word.

**Theorem 1.8 (Flip word flip word).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.flip_word_flip_word`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.flip_word_flip_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Flipping all signs twice recovers the original signed word.

**Definition 1.9 (Antipode).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.antipode`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.antipode` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Flip all signs of a nonempty consistent signed word.

**Definition 1.10 (Odd).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Odd`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Odd` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

An antipodal pair receives opposite labels.

**Definition 1.11 (No complement).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.NoComplement`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.NoComplement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

No comparable pair of words receives opposite labels.

**Definition 1.12 (Restrict labelling).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.restrictLabelling`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.restrictLabelling` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

Restrict the labelling to the equator where the last coordinate is unassigned.

**Definition 1.13 (Full chain).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.FullChain`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.FullChain` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A nested chain of consistent words with one word at each rank from zero through the full dimension.

**Definition 1.14 (Alternating north).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.AlternatingNorth`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.AlternatingNorth` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The north full chains whose labels in magnitude order alternate.

**Definition 1.15 (Positive boundary).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.PositiveBoundary`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.PositiveBoundary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

The equatorial faces with positively alternating labels.

**Definition 1.16 (Positive boundary equiv).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.positiveBoundaryEquiv`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.positiveBoundaryEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

For an odd labelling, the positively alternating equatorial faces correspond bijectively to the alternating north chains of the restricted labelling.

**Theorem 1.17 (Card positive boundary).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.card_positive_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.card_positive_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

For an odd labelling in dimension at least two, the positively alternating equatorial face count equals the alternating north-chain count in the restricted labelling.

**Definition 1.18 (Face).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Face`

*Formalization.* `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Face` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

A north chain with one positive rank missing, together with the missing rank.

**Theorem 1.19 (Hemisphere double count).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.hemisphere_double_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.hemisphere_double_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

With no complementary comparable labels, the alternating north-chain and positively alternating boundary-face counts agree modulo two.

**Theorem 1.20 (Alternating north parity).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.alternating_north_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.alternating_north_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska (2026). *Fair splitting of necklaces with valued beads*. URL: <https://arxiv.org/abs/2612.09956v1>.

*Commentary.*

In every positive dimension the alternating north-chain count is odd under oddness and the no-complement assumption.

**Theorem 1.21 (Exists complementary pair).**

Lean statement: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.exists_complementary_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.exists_complementary_pair` (`✓ std3`). ∎

*Citation.* Guantao Chen, Hein van der Holst, and Shengze Wang (2026). *High-chromatic tournament parts without a complete pair of cyclic triangles*. DOI: [10.48550/arXiv.2610.37920](https://doi.org/10.48550/arXiv.2610.37920). URL: <https://arxiv.org/abs/2610.37920v1>.

*Commentary.*

In dimension d > 0, any odd labelling by d−1 magnitudes has a comparable pair with the same magnitude and opposite signs. For d ≥ 2 this is the classical octahedral Tucker lemma. In dimension one, the singleton positive word is a vertex and the label set is empty, so no labelling exists. The Lean proof uses the hemisphere incidence parity argument above.

## References

- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.AlternatingNorth`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Face`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.FiniteLabel`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.FullChain`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Labelling`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.NoComplement`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Odd`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.PositiveBoundary`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.Vertex`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.alternating_north_parity`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.antipode`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.card_positive_boundary`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.exists_complementary_pair`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.flipWord`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.flip_word_flip_word`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.hemisphere_double_count`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.mem_flip_word`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.opposite`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.opposite_opposite`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.positiveBoundaryEquiv`
- Truth anchor: `D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker.restrictLabelling`
- Dependency: [D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion](SignedChainInsertion.md)
- Dependency: [D5/S3/Combinatorics/FairDivision/Necklace/SignedChainLabels](SignedChainLabels.md)

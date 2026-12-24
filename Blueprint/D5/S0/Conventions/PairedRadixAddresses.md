# Paired Radix Addresses

## Abstract

Paired radix addresses and the support of the coordinate projection.

A word in base b consists of three digits in increasing significance. The input is written i and the output o. Subscripts x, y and z name the three digit positions. An address on either scale is taken as its natural value.

**Theorem 1.1 (Two positional encodings and their equality condition).**

$$\forall (b : \mathbb{N}), \forall (i : \operatorname{Word}\left(b\right)), \forall (o : \operatorname{Word}\left(b\right)), (\operatorname{flat}\left(b, (i, o)\right) = i_{x} + b \times i_{y} + b^{2} \times i_{z} + b^{3} \times (o_{x} + b \times o_{y} + b^{2} \times o_{z})) \land ((\operatorname{interleaved}\left(b, (i, o)\right) = (i_{x} + b \times o_{x}) + b^{2} \times (i_{y} + b \times o_{y}) + b^{4} \times (i_{z} + b \times o_{z})) \land ((\operatorname{flat}\left(b, (i, o)\right) = \operatorname{interleaved}\left(b, (i, o)\right)) \Leftrightarrow ((i_{y} = i_{z}) \land ((i_{z} = o_{x}) \land (o_{x} = o_{y})))))$$

*Proof.* Machine-checked in Lean as `D5/S0/Conventions/PairedRadixAddresses.address_formulas` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both maps are equivalences from pairs of words to the finite address interval. The flat address uses the input and output as two blocks. The interleaved address puts the input and output of each axis next to each other. Comparing the six positions gives the displayed equality condition.

**Theorem 1.2 (Complementary pairs force adjacent ones).**

$$\forall (i : \operatorname{Word}\left(4\right)), \forall (o : \operatorname{Word}\left(4\right)), \forall (t : \mathbb{N}), ((i_{x} + o_{x} = 3) \land (i_{y} + o_{y} = 3)) \Rightarrow (\operatorname{land}\left(\operatorname{interleaved}\left(4, (i, o)\right) + 4096 \times t, \operatorname{shiftRight}\left(\operatorname{interleaved}\left(4, (i, o)\right) + 4096 \times t, 1\right)\right) \neq 0)$$

*Proof.* Machine-checked in Lean as `D5/S0/Conventions/PairedRadixAddresses.interleaved_has_adjacent_ones` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each of the two low axes contributes a complementary pair of base-four digits. Of the four possible nibbles, only nine has no internal adjacent ones. Two nines have adjacent ones at their join. The seven low positions of the adjacency mask are independent of the remaining digits.

At radix four the input and output each have 64 values. Write their natural indices as i and o. The flat address is i + 64 o. For the complementary six-bit case i + o = 63, the low block is the bitwise complement of the high block. The existing theorem D5/S0/Automata/ComplementaryBitBlocks.no11_complementary_append_iff_parity says that for the concatenation to satisfy No-11, both blocks must alternate and an even block length requires the high block to end in zero. At length six this forces o = 42 and i = 21, with flat address 0xA95. The three base-four digits of i are all one, and those of o are all two. The interleaved formula gives 0x999, whose adjacent-ones mask is 0x088. More generally i + o = 63 forces each pair of base-four digits to sum to three by the absence of carries. The preceding two-axis theorem therefore excludes every complementary interleaved address from the No-11 condition. The same pair of coordinates can have different outcomes in the adjacent-bit test.

For base four, a matrix-unit coordinate is diagonal if each digit is zero or three. The block function selects input and output by their diagonal flags. The projection D zeros the off-diagonal coordinates. The set S contains exactly the pairs consisting of a diagonal coordinate taken twice.

**Theorem 1.3 (Unique block membership and exact block sizes).**

$$(\forall (p : \operatorname{Word}\left(4\right) \times \operatorname{Word}\left(4\right)), \operatorname{ExistsUnique}\left(((f : Bool \times Bool) \mapsto p \in \operatorname{block}\left(f.1, f.2\right))\right)) \land (\forall (a : Bool), \forall (b : Bool), \operatorname{card}\left(\operatorname{block}\left(a, b\right)\right) = (\operatorname{if}\left((a = true)\right) \operatorname{then}\left(8\right) \operatorname{else}\left(56\right)) \times (\operatorname{if}\left((b = true)\right) \operatorname{then}\left(8\right) \operatorname{else}\left(56\right)))$$

*Proof.* Machine-checked in Lean as `D5/S0/Conventions/PairedRadixAddresses.block_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each word has one diagonal flag. Independent choices of the input and output give the product of their two class sizes. There are eight diagonal words and fifty-six others. With the input flag first, the diagonal-to-diagonal, off-diagonal-to-diagonal, diagonal-to-off-diagonal, and off-diagonal-to-off-diagonal blocks have sizes 64, 448, 448, and 3136.

**Theorem 1.4 (Eight coefficients survive the projection).**

$$(\operatorname{card}\left(S\right) = 8) \land ((S \subseteq \operatorname{block}\left(true, true\right)) \land (\forall (i : \operatorname{Word}\left(4\right)), \forall (o : \operatorname{Word}\left(4\right)), D\left(((w : \operatorname{Word}\left(4\right)) \mapsto \operatorname{if}\left((i = w)\right) \operatorname{then}\left(1\right) \operatorname{else}\left(0\right)), o\right) = \operatorname{if}\left(((i, o) \in S)\right) \operatorname{then}\left(1\right) \operatorname{else}\left(0\right)))$$

*Proof.* Machine-checked in Lean as `D5/S0/Conventions/PairedRadixAddresses.dephase_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here the coefficients are natural numbers. Each diagonal basis vector maps to itself. Each off-diagonal basis vector maps to zero. The eight surviving coefficients all equal one.

**Theorem 1.5 (Idempotence and failure of left inversion).**

$$\forall (A : Type) [\operatorname{Zero}\left(A\right)], \forall (a : A), (a \neq 0) \Rightarrow ((\forall (m : \operatorname{Word}\left(4\right) \to A), D\left(D\left(m\right)\right) = D\left(m\right)) \land (\neg (\exists (r : (\operatorname{Word}\left(4\right) \to A) \to (\operatorname{Word}\left(4\right) \to A)), \forall (m : \operatorname{Word}\left(4\right) \to A), r\left(D\left(m\right)\right) = m)))$$

*Proof.* Machine-checked in Lean as `D5/S0/Conventions/PairedRadixAddresses.dephase_projection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying the projection twice erases the same coordinates. A vector supported on one erased coordinate with a nonzero coefficient maps to the same vector as zero.

The squaring recurrence for the sequence 2 raised to the power 2 raised to n follows from the natural-number exponent law. Its first four values are 2, 4, 16, and 256. The adjacent-bit and projection conclusions above use the three-axis coordinate convention, and their physical realization and implementation properties require separate premises.

## References

- Truth anchor: `D5/S0/Conventions/PairedRadixAddresses.address_formulas`
- Truth anchor: `D5/S0/Conventions/PairedRadixAddresses.block_partition`
- Truth anchor: `D5/S0/Conventions/PairedRadixAddresses.dephase_projection`
- Truth anchor: `D5/S0/Conventions/PairedRadixAddresses.dephase_support`
- Truth anchor: `D5/S0/Conventions/PairedRadixAddresses.interleaved_has_adjacent_ones`

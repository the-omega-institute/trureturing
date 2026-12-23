# The Nested Klein Word

## Abstract

Exact rotation, fixed words and reversible cuts of the 60-bit nested word.

Words have width 64. The mask M retains the lowest 60 bits. Zoom rotates those bits six places and complements them. For a cut at depth n, split returns the high part after shifting and the low bits, with cut location six times the natural difference 10 minus n. The alternating word repeats five pairs of the seed and its complement, starting from the least significant end. An allowed cut is a natural number at most ten. The function splitAtAllowedCut restricts split to those cut depths.

**Theorem 1.1 (Rejoining every allowed cut).**

$$\forall (w : \operatorname{Word}\left(64\right)), \forall (n : \mathbb{N}), n \le 10 \Rightarrow \operatorname{rejoin}\left(n, \operatorname{split}\left(w, n\right)\right) = \operatorname{mask}\left(w, M\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.rejoin_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each retained bit is selected from the original high or low part by its position.

**Theorem 1.2 (Ten zooms recover the masked word).**

$$\forall (w : \operatorname{Word}\left(64\right)), \operatorname{zoomIterate}\left(10, w\right) = \operatorname{mask}\left(w, M\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.zoom_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Ten rotations give one full cycle and ten complements cancel.

**Theorem 1.3 (Alternating words remain fixed under iteration).**

$$\forall (n : \mathbb{N}), \forall (a : \operatorname{Word}\left(6\right)), \operatorname{zoomIterate}\left(n, \operatorname{alternating}\left(a\right)\right) = \operatorname{alternating}\left(a\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.all_iterations_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rotated word agrees with the complement at each of the ten slots, including the wrap.

**Theorem 1.4 (Every fixed word comes from its lowest six bits).**

$$\forall (w : \operatorname{Word}\left(64\right)), \operatorname{zoom}\left(w\right) = w \Leftrightarrow (\exists (a : \operatorname{Word}\left(6\right)), w = \operatorname{alternating}\left(a\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.fixed_word_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The upper four bits are zero at a fixed point. Each higher six-bit slot is the complement of its predecessor. Induction from the lowest slot forces the word.

**Theorem 1.5 (Distinct cuts under a leading bit).**

$$\forall (w : \operatorname{Word}\left(64\right)), \operatorname{bit}\left(w, 59\right) = \operatorname{true}\left(\right) \Rightarrow \operatorname{Injective}\left(\operatorname{splitAtAllowedCut}\left(w\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.split_injective_of_top_bit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If bit 59 is set, the larger cut has that bit at a position beyond all retained bits of the smaller cut's high part. Their high parts differ.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.all_iterations_fixed`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.fixed_word_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.rejoin_split`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.split_injective_of_top_bit`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/NestedKleinWord.zoom_ten`

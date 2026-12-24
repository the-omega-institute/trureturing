# Complementary Bit Blocks

## Abstract

Alternation and the join characterize absence of adjacent ones in complementary bit blocks.

**Theorem 1.1 (Internal alternation and the boundary condition).**

$$\operatorname{No11}\left(\operatorname{concat}\left(q, \operatorname{complement}\left(q\right)\right)\right) \iff \operatorname{Alternating}\left(q\right) \land \operatorname{No11AtJoin}\left(q\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ComplementaryBitBlocks.no11_complementary_append_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The high block q and its bitwise complement have the same positive length. An adjacent pair internal to the high block cannot be 11. Its complement in the low block cannot be 11 either, so the original pair cannot be 00. The remaining pair joins the last high bit to the first low bit.

**Theorem 1.2 (Parity determines which alternating blocks pass the join).**

$$\operatorname{No11}\left(\operatorname{concat}\left(q, \operatorname{complement}\left(q\right)\right)\right) \iff \operatorname{Alternating}\left(q\right) \land {\operatorname{OddLength}\left(q\right) \lor \operatorname{EndsInZero}\left(q\right)}$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ComplementaryBitBlocks.no11_complementary_append_iff_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Odd block lengths admit either alternating phase. Even block lengths require that the high block end in zero. In length two, 10 followed by 01 passes, while 01 followed by 10 has adjacent ones at the join. In section 38.25 of Quantum Geometry, length three gives 21 and 42. The additional ordering of the high and low block values selects 42. The statement concerns bit words and their order.

## References

- Truth anchor: `D5/S0/Automata/ComplementaryBitBlocks.no11_complementary_append_iff`
- Truth anchor: `D5/S0/Automata/ComplementaryBitBlocks.no11_complementary_append_iff_parity`

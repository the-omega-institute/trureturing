# Deleting an operation from the three-axis word language

## Abstract

Composition, halfword exchange and axis cycling have independent deletion obstructions.

A term is fixed before its inputs are given and may use any fixed twelve-bit word as a literal. Composition acts on affine words, halfword exchange interchanges scale and shift, and the routing gate applies one fixed axis permutation to both halves. For the three-cycle, the output axes zero, one, and two read the input axes two, zero, and one.

**Theorem 1.1 (Deleting composition prevents binary XOR).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.xor_not_represented_without_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.xor_not_represented_without_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With only unary operations above its leaves, a term is constant or depends on one input. Packed XOR returns zero on the pair (0,0) and one on both (1,0) and (0,1). Thus it depends on both input words.

**Theorem 1.2 (Deleting halfword exchange preserves agreement of the high halves).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.swap_not_represented_without_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.swap_not_represented_without_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composition multiplies scales and axis cycling only permutes their digits. The input codes 0 and 1 have the same high half. Halfword exchange sends them to 0 and 64, which have different high halves.

**Theorem 1.3 (Deleting the cycle isolates every axis).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.cycle_not_represented_without_route`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.cycle_not_represented_without_route` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composition and halfword exchange preserve agreement on both digits of each axis. Codes 0 and 16 agree on axis zero. The cycle sends them to 0 and 1, which differ on that axis.

**Theorem 1.4 (Exchanging the first two axes leaves axis two isolated).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.cycle_not_represented_with_first_two_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.cycle_not_represented_with_first_two_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the routing gate fixed to exchange axes zero and one, every term still preserves agreement on both digits of axis two. Codes 0 and 4 agree on axis two, while cycling sends them to 0 and 16. The deletion results show that each operation is necessary within the proposed set for expressing all finite-arity word functions. Full expressibility requires a separate construction.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.cycle_not_represented_with_first_two_exchange`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.cycle_not_represented_without_route`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.swap_not_represented_without_swap`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm.xor_not_represented_without_comp`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality](AxisTermLocality.md)

# One shared axis exchange for the six-state controller

## Abstract

The six-state instruction words require exactly one shared exchange of axes zero and one.

The inputs are the original state and scanned symbol words. The outputs encode the next state and the operation, with the word pair zero and thirteen for a true halt.

**Theorem 1.1 (Neither word is axis local).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.no_local_output`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.no_local_output` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inputs at state zero and state four on a blank agree on axis zero. The next states differ there. At state zero, a blank and a separator agree on axis one, but the operation codes seven and eight differ there. Any finite circuit without an axis exchange can be unfolded into fixed terms, each of which preserves axis agreement.

**Theorem 1.2 (Packing two ordinary words for one exchange).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.routed_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.routed_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two ordinary words, the lifted symbol has unit multiplier and the original symbol as its shift. Composing it after the halfword swap of the state packs their digits into separate halves. This equals their indicated packed XOR. The exchange acts on both halves at once, and the lifted symbol is also used to recover the symbol.

**Theorem 1.3 (Agreement with the compiled instruction).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.controlWords_eq_table`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.controlWords_eq_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every state and every scanned symbol, both words of the fixed circuit equal the compiled instruction words. Each of the first two axes has access to the low state digit, the high state digit and the symbol. The circuit evaluates a polynomial in these digits over the four-element field for each output. Its constants and gates are fixed before the inputs arrive. Both outputs use the same exchanged word.

Count composition, halfword swap and axis exchange as single gates. The routing uses 25 gates. Twelve cubics use six compositions each, with three shared products of the symbol and a leading coefficient. Ten combinations of a product and a sum use five gates each. This gives 112 compositions, 31 halfword swaps and one axis exchange, with depth 30 and 26 distinct word constants.

Evaluate the state before the operation. Within each output, evaluate the six cubics in order three, two, one, zero, five, four and combine them as their operands become available. Allocating each result before releasing its last-used operands takes at most nine temporary words, excluding inputs, constants and the two output slots. The table has 48 words. The minimum concerns axis exchanges alone.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.controlWords_eq_table`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.no_local_output`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController.routed_eq`
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](../../../../S0/Computability/WordNetwork/Simulation.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/XorFromComposition](XorFromComposition.md)

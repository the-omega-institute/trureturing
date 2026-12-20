# Six-Input Logical LUT Wiring

## Abstract

Bit selection commutes with evaluation of a NAND gate list.

**Theorem 1.1 (Evaluating NAND gates and reading one address commute).**

$$\forall m \in \operatorname{Fin}\left(64\right),\; \forall w \in \operatorname{List}\left(\operatorname{BitVec}\left(64\right)\right),\; \forall g \in \operatorname{List}\left(Gate\right),\; \operatorname{map}\left(\operatorname{readAt}\left(m\right), \operatorname{evaluateWith}\left(wordNAND, 0, w, g\right)\right) = \operatorname{evaluateWith}\left(boolNAND, false, \operatorname{map}\left(\operatorname{readAt}\left(m\right), w\right), g\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Computability/LogicalLutWiring.evaluation_at_address` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any address m, read the selected bit of each initial word. Evaluate the same list of gates on those Boolean values. The resulting wire list agrees with selecting that bit from each wire of the word evaluation. Out-of-range wire references use zero for words and false for Boolean values.

## References

- Truth anchor: `D5/S0/Computability/LogicalLutWiring.evaluation_at_address`

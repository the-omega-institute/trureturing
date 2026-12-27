# Reversing a sequence of marked blocks

## Abstract

A finite stack controller reverses marked blocks with an exact fuel threshold.

A block begins with a three-bit header. When both outer bits are zero, a unary payload follows, consisting of any number of ones and a terminating zero. The other six headers stand alone.

The fixed controller has 35 states and three Boolean stacks. It reads the input from register zero, storing complete blocks in reverse order on register one. For a unary payload it pushes the terminator first, then one bit for each one it reads. It pushes the header from last bit to first. Two transfers through register two return the result to register zero.

**Theorem 1.1 (Exact execution on complete blocks).**

Lean statement: `D5/S0/Rewriting/TypedSKTokenTurn.turn_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKTokenTurn.turn_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite list of complete blocks, let n be the bit length of their concatenation. With at least six times n plus four instructions of fuel the machine halts successfully. Register zero contains the concatenation in reverse block order with every block intact. Both other registers are empty. Smaller fuel gives no observation, even for an empty input.

Each bit pays for one pop and one push in each of the three passes. Each pass ends with one empty pop, and the final halt costs one instruction. An incomplete header or a missing unary terminator leads to the rejecting halt.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKTokenTurn.turn_run`
- Dependency: [D5/S0/Computability/BinaryMachine/StackMachine](../Computability/BinaryMachine/StackMachine.md)

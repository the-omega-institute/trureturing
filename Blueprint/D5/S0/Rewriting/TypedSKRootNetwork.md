# A word network for the selected redex

## Abstract

A checked control quotient preserves every tape step of a selected SK rewrite.

The stack controller starts at the home tape of the five registers. Its finite control has 16,806 encoded slots. From the initial state, the four-symbol transition closure has 4,226 states. The certificate assigns these states to 3,110 classes and selects a representative of each class.

For each retained state the check covers a blank, both bits and a separator. A halt must keep its decision. A move must keep the written symbol and direction, and its successor must be in the domain and in the same class as the representative's successor. The word table has 12,440 entries of two words each.

**Theorem 1.1 (Exact fuel agreement and a sufficient budget).**

Lean statement: `D5/S0/Rewriting/TypedSKRootNetwork.network_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKRootNetwork.network_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every structural K or S redex with enclosing bits, the loader derives the initial registers and home tape from the redex and encodes the tape for the network. At every physical fuel, the network matches the original controller started on that home tape, including exhaustion, the halting decision and the word encoding of the entire final tape. At or above the stack simulation budget for the redex, the network halts successfully and the returned head exposes the contracted stream.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKRootNetwork.network_run`
- Dependency: [D5/S0/Computability/BinaryMachine/ControlQuotient](../Computability/BinaryMachine/ControlQuotient.md)
- Dependency: [D5/S0/Computability/BinaryMachine/StackSimulation](../Computability/BinaryMachine/StackSimulation.md)
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](../Computability/WordNetwork/Simulation.md)
- Dependency: [D5/S0/Rewriting/TypedSKRootRewrite](TypedSKRootRewrite.md)

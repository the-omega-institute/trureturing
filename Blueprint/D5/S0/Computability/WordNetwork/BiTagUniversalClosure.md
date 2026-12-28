# Discovering the native interpreter labels

## Abstract

A finite-support witness bounds executable discovery of native control labels.

A finite-support theorem bounds the labels reachable from the native start. Discover them by following the actual transitions over all numbered alphabet cells, using executable structural equality to avoid repeated labels. The resulting list contains the start label and is closed under every local transition.

**Theorem 1.1 (Decode the numbered right tape).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalClosure.decode_right_list`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalClosure.decode_right_list` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Decoding any blank-extended tape made from a finite list of numbered symbols gives the same blank-extended tape as applying the inverse alphabet equivalence to each member of the list.

**Theorem 1.2 (The numbered interpreter gives the same partial tape).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalClosure.numbered_evaluation`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalClosure.numbered_evaluation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every interpreter syntax and query number, start the numbered machine at the discovered start label. Decode the entire inclusive right tape of its partial evaluation. The result equals the original native single-tape evaluation, including its domain of termination.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalClosure.decode_right_list`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalClosure.numbered_evaluation`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagUniversalNumbering](BiTagUniversalNumbering.md)

# A concrete bounded numerical evaluator

## Abstract

A concrete list program evaluates bounded numerical codes using an explicit return stack.

The list program evaluates the numerical syntax by a fixed-width return stack. Each frame records the data required to continue the pending call, including the local budget. Its trace follows the constructor cases of the numerical code. Exhaustion is explicitly recorded, including the zero-budget case.

**Theorem 1.1 (The concrete body computes the exact bounded result).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagConcreteEvaln.bounded_body_correct`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagConcreteEvaln.bounded_body_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every budget and code number, the fixed list body returns the singleton containing the encoded result of the corresponding bounded numerical evaluation on zero. Absence is encoded by zero and a returned value by its successor. The statement also applies to budget zero.

**Theorem 1.2 (A fixed code computes the original partial result).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagConcreteEvaln.concrete_interpreter_correct`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagConcreteEvaln.concrete_interpreter_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Feed the concrete bounded body into the probe and increasing search. The resulting fixed code, on the singleton query list, gives exactly the singleton original numerical value whenever it is defined, and is undefined whenever that value is undefined.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagConcreteEvaln.bounded_body_correct`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagConcreteEvaln.concrete_interpreter_correct`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagBoundedProbe](BiTagBoundedProbe.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagCodePrimitives](BiTagCodePrimitives.md)

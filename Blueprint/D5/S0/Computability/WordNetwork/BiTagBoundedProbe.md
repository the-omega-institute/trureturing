# A bounded result as a search instruction

## Abstract

Numeric bounded-evaluation results drive a concrete universal search instruction.

The bounded evaluator of the encoded numerical program on zero produces either no result or a number. Encode absence by zero and a returned number by its successor, so a successful zero output is distinct from exhaustion.

**Theorem 1.1 (Build the two search branches from the scalar result).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagBoundedProbe.probe_spec`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagBoundedProbe.probe_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose a list program computes the encoded bounded result on every pair of budget and query. The constructed probe returns the stop indicator and decoded value on success, or the continuation indicator, incremented budget and original query on exhaustion.

**Theorem 1.2 (Use the probe in the universal interpreter).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagBoundedProbe.interpreter_correct`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagBoundedProbe.interpreter_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same hypothesis on the bounded body makes the assembled search program a universal interpreter of the numerical code. The equality is of partial evaluations, so it retains both values and undefined queries.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagBoundedProbe.interpreter_correct`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagBoundedProbe.probe_spec`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagCodePrimitives](BiTagCodePrimitives.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagUniversalSearch](BiTagUniversalSearch.md)

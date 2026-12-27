# List-code operations for the concrete numerical interpreter

## Abstract

List-code operations and their exact partial evaluation equations.

The numerical interpreter uses list-code primitives to select and assemble registers, conditionally continue execution and start a primitive recursion. The following equations use partial evaluation, so composed computations retain their definedness requirements.

**Theorem 1.1 (Composition).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.eval_comp`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.eval_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two codes and any input list, evaluation of their composition is partial binding of the second code's result into evaluation of the first code.

**Theorem 1.2 (Construct a list with a newly computed head).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.eval_cons`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.eval_cons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two codes and input list, evaluating the cons code binds the two partial evaluations, using the first result's defaulted head followed by the second result.

**Theorem 1.3 (Drop registers).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_drop`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_drop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any natural index and input list, the drop code returns the result of dropping that many elements from the input.

**Theorem 1.4 (Read one register).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_get`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_get` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural index and input list, the get code returns the singleton of the defaulted first element of the list after dropping the index.

**Theorem 1.5 (A literal register value).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_literal`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_literal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural number and every input list, its literal code returns that number in a singleton list.

**Theorem 1.6 (Evaluate and assemble the register fields).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_fields`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_fields` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary lists of codes and values, suffix code, input and suffix result, if each code evaluates on the input to its corresponding singleton and the suffix evaluates to the specified result, the fields code returns the values followed by that suffix result.

**Theorem 1.7 (Select the zero branch).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.choose_zero_result`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.choose_zero_result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary test and branch codes and input, if the test returns a singleton zero, evaluation of the conditional code is exactly evaluation of its zero branch on that input.

**Theorem 1.8 (Select the successor branch).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.choose_succ_result`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.choose_succ_result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary test and branch codes, input and natural number, if the test returns a singleton successor, evaluation of the conditional code is exactly evaluation of its positive branch on that input.

**Theorem 1.9 (Begin primitive recursion at zero).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_prec_zero`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_prec_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any base and body codes, input list and value, if the base code on that input returns the singleton value, evaluating their primitive recursion on the input prefixed by zero returns the same singleton.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.choose_succ_result`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.choose_zero_result`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.eval_comp`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.eval_cons`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_drop`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_fields`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_get`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_literal`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagCodePrimitives.evaluate_prec_zero`

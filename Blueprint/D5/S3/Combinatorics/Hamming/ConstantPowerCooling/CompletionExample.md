# An explicit example on support A

## Abstract

A nonempty family of completions.

**Theorem 1.1 (The finite design).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample.example_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample.example_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Decode support A on bit positions zero through 55. Its 56 distinct rows have size eleven and every two distinct rows share exactly two points.

**Theorem 1.2 (An explicit two-row completion).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample.example_completion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample.example_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Using zero-based indices, rows 41 and 43 complete rows 0, 1, 3 and 25. Each used point occurs an odd number of times among the six rows. The singleton family containing this pair satisfies the completion predicate.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample.example_completion`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompletionExample.example_parameters`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwoRowCompletion](TwoRowCompletion.md)

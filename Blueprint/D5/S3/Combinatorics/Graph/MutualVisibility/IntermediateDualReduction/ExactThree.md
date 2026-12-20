# Exact-three CNF and dual visibility

## Abstract

The graph reduction preserves satisfiability for unary-prefix exact-three CNF words.

**Theorem 1.1 (Exact-three CNF words).**

Lean statement: `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction/ExactThree.encoded_exact_three_iff_dual`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction/ExactThree.encoded_exact_three_iff_dual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The source word starts with the unary clause count. Each clause encodes its unary length, then its literals in order. Each literal begins with its sign bit, one for positive, followed by its unary variable index. Each unary numeral ends in a zero.

The word is in the satisfiable exact-three language exactly when it encodes a well-formed clause list whose constructed graph has a dual set at its prescribed fault level. Preserve the original clause and slot order and append one all-negative clause on three fresh variables. Extending an assignment by setting these variables false satisfies the appended clause, and restricting a graph-derived assignment satisfies the original list. The appended clause also gives the empty formula a valid constructor input.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction/ExactThree.encoded_exact_three_iff_dual`
- Dependency: [D5/S0/Computability/BinaryMachine/UnaryWords](../../../../../S0/Computability/BinaryMachine/UnaryWords.md)
- Dependency: [D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction](../IntermediateDualReduction.md)

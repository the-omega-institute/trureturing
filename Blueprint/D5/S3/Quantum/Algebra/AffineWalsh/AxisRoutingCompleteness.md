# Completeness with a cyclic axis gate

## Abstract

A cyclic axis gate makes the fixed affine word language complete at every finite arity.

**Theorem 1.1 (Every finite-arity word function has a fixed representing term).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingCompleteness.representable_with_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingCompleteness.representable_with_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given any function on n word inputs, choose one term that works on every assignment. Its operations are composition, halfword exchange, and the same cyclic axis permutation on both halves. Every word is available as a fixed literal. At arity zero the term supplies the chosen constant.

For each input the construction makes three temporary words using zero, one, and two rotations. At output axis k, the copy rotated by k minus i modulo three carries the original axis i. The three axis-local views can therefore each reconstruct the entire original assignment. On arbitrary temporary words the construction evaluates the function separately on the assignment reconstructed by each axis and keeps that output axis. On rotation assignments all three reconstructions agree.

The axis-local construction gives a fixed XOR-free term on the temporary inputs. Substituting the original input or its indicated rotation for each variable preserves evaluation by induction over the term. The resulting term uses only the original input variables.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingCompleteness.representable_with_cycle`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm](AxisRoutingTerm.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisTermCompleteness](AxisTermCompleteness.md)

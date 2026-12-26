# Rigid integral families of channel operators

## Abstract

Trace preservation is rigid for integral matrices with constant column sums.

**Theorem 1.1 (One signed permutation exhausts the family).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/IntegralKraus.integral_kraus_permutation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/IntegralKraus.integral_kraus_permutation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Trace preservation says the squared entries, taken across the whole family in any fixed input column, sum to one. Integrality leaves exactly one nonzero entry of magnitude one in each input column.

Each operator has the same column sum on every input. The operator carrying the nonzero entry of one column must therefore carry that entry in every column with the same sign. The other operators vanish. Orthogonality of distinct input columns makes the occupied output rows distinct, giving a permutation.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/IntegralKraus.integral_kraus_permutation`

# Cardinality of the native cubic coinvariants

## Abstract

A cubic orbit sum determines the size of the actual integral coinvariant quotient.

Let L be a finite free integer module and g an integral linear equivalence such that x+g(x)+g(g(x))=0 for every x in L. Set D=1-g and Q=L/range(D), using the Coinvariants carrier from CubicHeisenbergPairing. Let I be the additive subgroup index of range(D). No bilinear form or perfectness assumption is needed for this count.

**Theorem 1.1 (Square index and half-rank cardinality).**

$$(\operatorname{card}\left(Q\right)^{2} = 3^{\operatorname{finrank}\left(Z, L\right)}) \land (I \neq 0) \land (\forall (n : N), (\operatorname{finrank}\left(Z, L\right) = \operatorname{mul}\left(2, n\right)) \Rightarrow \operatorname{card}\left(Q\right) = 3^{n})$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/CubicCoinvariantCardinality.cardinality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cubic orbit sum gives D²x=-3g(x). If Dx=Dy, applying D and cancelling the nonzero integer -3 shows g(x)=g(y), hence x=y. Surjectivity of g identifies D(range(D)) exactly with 3L. The injective-map index formula makes its index I², while the finite free multiplication-by-three formula makes it 3^rank. The additive subgroup quotient and the submodule quotient here have the same carrier, so I is exactly card(Q). This square is nonzero, and taking the unique natural square root in rank 2n gives card(Q)=3^n.

At rank 24 the actual quotient has 3^12=531441 elements. These are the charge labels of the paired quotient when the hypotheses of the pairing theorem also hold. The 3^6=729 dimension of a corresponding irreducible finite Heisenberg representation is a separate representation-theoretic statement; this theorem proves the quotient count. For the positive primitive cube root zeta, the Bakalov–Kac commutator remains zeta to the negative of the native ternary pairing. The count is independent of that sign choice. A concrete Leech automorphism and the original charged sewing still require their own construction and verification.

## References

- Truth anchor: `D5/S3/QuadraticForms/CubicCoinvariantCardinality.cardinality`
- Dependency: [D5/S3/QuadraticForms/CubicHeisenbergPairing](CubicHeisenbergPairing.md)

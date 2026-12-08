# The low conductor and zero offset cases

## Abstract

The fixed-shift and residue counts treat the low conductor and zero offset.

For c ≤ 2m, shift a decomposable terminal lift by the largest positive nonmaximal Apéry element. Recover the lift from the primitive or from the first coordinate of its incidence. When L = 2m, the Frobenius number exceeds L. The sum L + m belongs to the semigroup and exceeds L, so it also exceeds the Frobenius number. These bounds give 2m < c ≤ 3m. Every positive Apéry element is at least m + d for d = c − 2m. The decomposable ones occupy an interval of size m − d, leaving at least d − 1 positive primitives.

**Theorem 1.1 (conjecture49 of conductor le two mul).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , P.conductor \le 2 P.m \Rightarrow P.type \le P.edim - 1 + P.sigma$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases.conjecture49_of_conductor_le_two_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.2 (conjecture49 of two mul lt conductor of last eq two mul).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , P.last = 2 P.m \Rightarrow P.type \le P.edim - 1 + P.sigma$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases.conjecture49_of_two_mul_lt_conductor_of_last_eq_two_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases.conjecture49_of_conductor_le_two_mul`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases.conjecture49_of_two_mul_lt_conductor_of_last_eq_two_mul`
- Dependency: [D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction](Reduction.md)

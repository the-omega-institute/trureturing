# The charge for two high summands

## Abstract

The high-summand charge separates the remaining mixed lifts.

Put d = c − 2m. A high summand belongs to [m+d,2m). Each integer in this interval supplies either itself as an available primitive or a gap pair whose second coordinate is 2m. The high-plus-high lifts occupy an interval of size m − d. The remaining lifts have a mixed decomposition, and their target restrictions separate the two injections.

**Theorem 1.1 (remainingLift mixed).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( d , n : \mathbb{N} ) , ( P.conductor = 2 P.m + d \land P.conductor \le 3 P.m \land n \in remainingLifts ( P , d ) ) \Rightarrow \exists ( i , p , q : \mathbb{N} ) , n = 3 P.m + i \land P.last < 2 P.m + i \land i < d \land i = p + q \land P.m + p \in S \land 2 P.m + q \in S \land 2 P.m + p \le P.last \land 2 P.m + q \le P.last$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.remainingLift_mixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.2 (conjecture49 of remainingCharge).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( d : \mathbb{N} ) , ( P.conductor = 2 P.m + d \land 2 P.m < P.last \land Nonempty ( Embedding ( remainingLifts ( P , d ) , \{ t : Sum ( P.availablePrimitives , P.dPrime ) | IsLowTarget ( P , d , t ) \} ) ) ) \Rightarrow P.type \le P.edim - 1 + P.sigma$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.conjecture49_of_remainingCharge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.conjecture49_of_remainingCharge`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.remainingLift_mixed`
- Dependency: [D5/S3/Arith/NumericalSemigroups/Marashdeh/Reduction](Reduction.md)

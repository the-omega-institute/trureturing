# The charge for two high summands

## Abstract

The high-summand charge separates the remaining mixed lifts.

A high summand belongs to [m+d,2m). When L > 2m and c ≤ 2m + d, each integer in this interval supplies either itself as an available primitive or a gap pair whose second coordinate is 2m. The same conductor bound limits the number of high-plus-high lifts to m − d. For d = c − 2m in the mixed decomposition, the conductor determines both the cutoff for high summands and the upper bound on the mixed offset. The low and high target restrictions separate the two injections. If c ≤ 2m or L = 2m, the corresponding conductor case gives the inequality directly.

**Theorem 1.1 (remainingLift mixed).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( d , n : \mathbb{N} ) , ( P.conductor = 2 P.m + d \land n \in remainingLifts ( P , d ) ) \Rightarrow \exists ( i , p , q : \mathbb{N} ) , n = 3 P.m + i \land P.last < 2 P.m + i \land i < d \land i = p + q \land P.m + p \in S \land 2 P.m + q \in S \land 2 P.m + p \le P.last \land 2 P.m + q \le P.last$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.remainingLift_mixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.2 (conjecture49 of remainingCharge).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( d : \mathbb{N} ) , ( P.conductor \le 2 P.m + d \land Nonempty ( Embedding ( remainingLifts ( P , d ) , \{ t : Sum ( P.availablePrimitives , P.dPrime ) | IsLowTarget ( P , d , t ) \} ) ) ) \Rightarrow P.type \le P.edim - 1 + P.sigma$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.conjecture49_of_remainingCharge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.conjecture49_of_remainingCharge`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.remainingLift_mixed`
- Dependency: [D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases](ConductorCases.md)

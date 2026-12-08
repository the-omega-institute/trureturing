# The charge for two high summands

## Abstract

The high-summand charge separates the remaining mixed lifts.

A high summand at cutoff d belongs to [m+d,2m). For d = c − 2m in the mixed decomposition, the conductor determines both the cutoff for high summands and the upper bound on the mixed offset. If c ≤ 2m or L = 2m, the corresponding conductor case gives the inequality directly.

**Theorem 1.1 (remainingLift mixed).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( d , n : \mathbb{N} ) , ( P.conductor = 2 P.m + d \land n \in remainingLifts ( P , d ) ) \Rightarrow \exists ( i , p , q : \mathbb{N} ) , n = 3 P.m + i \land P.last < 2 P.m + i \land i < d \land i = p + q \land P.m + p \in S \land 2 P.m + q \in S \land 2 P.m + p \le P.last \land 2 P.m + q \le P.last$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.remainingLift_mixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Throughout, P contains the multiplicity and Frobenius data of S. Embedding carriers use the elements of their indicated finite sets.

**Theorem 1.2 (conjecture49 of remainingCharge).**

$$\forall ( S : AddSubmonoid ( \mathbb{N} ) ) ( P : Parameters ( S ) ) , \forall ( d : \mathbb{N} ) , Nonempty ( Embedding ( remainingLifts ( P , d ) , \{ t : Sum ( P.availablePrimitives , P.dPrime ) | IsLowTarget ( P , d , t ) \} ) ) \Rightarrow P.type \le P.edim - 1 + P.sigma$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.conjecture49_of_remainingCharge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a terminal lift n = a + b with both summands in S and in [m+d,2m), one has L + m < n ≤ F + m. If a < m + (c − 2m), then a + m is a semigroup member at most F, hence at most L. This gives n < a + 2m ≤ L + m, a contradiction. The same argument applies to b. Thus increasing the cutoff to D = max(d,c − 2m) preserves the high lifts and therefore the remaining lifts. Every low target at d is still low at D, so the supplied injection transports by inclusion of the target types.

When L > 2m, the derived bound c ≤ 2m + D limits the number of high-plus-high lifts to m − D in natural numbers. Each integer in [m+D,2m) supplies itself as an available primitive when present or a pseudo-Frobenius gap paired with 2m otherwise. These targets are outside the low target subtype at D, so the two injections combine into one charge on the decomposable terminal lifts.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.conjecture49_of_remainingCharge`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge.remainingLift_mixed`
- Dependency: [D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases](ConductorCases.md)

# Pell numbers and their companions

## Abstract

Pell numbers, their companions, the convergents of [1; 2, …, 2], and determinants.

The Pell numbers P start with P(0) = 0 and P(1) = 1, their companions Q with Q(0) = Q(1) = 1, and both satisfy X(n+2) = 2X(n+1) + X(n). All letters stand for natural numbers; differences are taken in the integers.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (One step of the Pell pair).**

$${(\forall n, \left(\operatorname{P}\left(n + 1\right) = \operatorname{P}\left(n\right) + \operatorname{Q}\left(n\right) \land \operatorname{Q}\left(n + 1\right) = 2 \cdot \operatorname{P}\left(n\right) + \operatorname{Q}\left(n\right)\right) \land \operatorname{gcd}\left(\operatorname{P}\left(n\right), \operatorname{Q}\left(n\right)\right) = 1)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PellCompanions.companion_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two recurrences of order two thus come from one step on pairs.

These are Omega.Arithmetic.ContinuedFraction.pell_companion_step and pell_companion_coprime.

**Theorem 1.2 (Three descriptions of the same fractions).**

$${(\forall p, q, \left(\left(\left(\operatorname{p}\left(0\right) = 1 \land \operatorname{q}\left(0\right) = 1\right) \land {(\forall k, \operatorname{p}\left(k + 1\right) = \operatorname{p}\left(k\right) + 2 \cdot \operatorname{q}\left(k\right))}\right) \land {(\forall k, \operatorname{q}\left(k + 1\right) = \operatorname{p}\left(k\right) + \operatorname{q}\left(k\right))}\right) \Rightarrow {(\forall k, \left(\operatorname{p}\left(k\right) = \operatorname{Q}\left(k + 1\right) \land \operatorname{q}\left(k\right) = \operatorname{P}\left(k + 1\right)\right) \land \operatorname{convergent}\left(\operatorname{oneTwos}\left(k\right)\right) = \operatorname{pair}\left(\operatorname{p}\left(k\right), \operatorname{q}\left(k\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PellCompanions.one_plus_root_two_powers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hypotheses describe the coefficients of (1 + √2)^(k+1) = p(k) + q(k)√2. The list oneTwos(k) consists of 1 followed by k entries 2, and convergent gives the pair of numerator and denominator of the continued fraction with these coefficients.

These are Omega.Arithmetic.ContinuedFraction.pell_machine_eq and convergentPair_one_twos_eq.

**Theorem 1.3 (The determinant of a recurrence of order two).**

$${(\forall a, n, \operatorname{U}\left(n + 2\right) \cdot \operatorname{U}\left(n\right) - \operatorname{U}\left(n + 1\right)^{2} = \left(-1\right)^{n + 1})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PellCompanions.recurrence_determinant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here U is the sequence with U(0) = 0, U(1) = 1 and U(n+2) = aU(n+1) + U(n). For a = 1 these are the Fibonacci numbers, and for a = 2 the Pell numbers.

This is Omega.Arithmetic.ContinuedFraction.linearRecurrence_determinant.

**Theorem 1.4 (Two determinants of the Pell pair).**

$${(\forall n, \operatorname{Q}\left(n + 1\right) \cdot \operatorname{P}\left(n\right) - \operatorname{Q}\left(n\right) \cdot \operatorname{P}\left(n + 1\right) = \left(-1\right)^{n + 1} \land \operatorname{Q}\left(n\right)^{2} - 2 \cdot \operatorname{P}\left(n\right)^{2} = \left(-1\right)^{n})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ContinuedFractions/PellCompanions.companion_determinants` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first equation compares neighbouring ratios Q/P. The second is the norm of Q(n) + P(n)√2.

These are Omega.Arithmetic.ContinuedFraction.pell_companion_cross_determinant and companionPell_norm.

## References

- Truth anchor: `D5/S3/Arith/ContinuedFractions/PellCompanions.companion_determinants`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PellCompanions.companion_step`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PellCompanions.one_plus_root_two_powers`
- Truth anchor: `D5/S3/Arith/ContinuedFractions/PellCompanions.recurrence_determinant`

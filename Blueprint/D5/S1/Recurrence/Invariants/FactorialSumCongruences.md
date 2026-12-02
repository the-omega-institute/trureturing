# Congruences and Divisibility for A000522

## Abstract

Congruences and divisibility closure for the A000522 factorial sums.

The factorial-sum sequence T is OEIS A000522. All indices and moduli below are natural numbers, and the alternating sum is in the integers.

**Theorem 1.1 (Periodic residues).**

$$\operatorname{T}\left(m + d\right) \equiv \operatorname{T}\left(m\right) \pmod{d}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Invariants/FactorialSumCongruences.t_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive shift by d preserves the residue modulo d, as in Sondow and Schalm, arXiv:0709.0671v3, Proposition A.5. The recurrence gives residue 1 at each multiple of d, and induction carries this equality to every index after it. At d=0 the identity is reflexive.

**Theorem 1.2 (Closure under positive divisors).**

$$0 < n \land d \mid n \land n \mid \operatorname{T}\left(n - 1\right) \Rightarrow d \mid \operatorname{T}\left(d - 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Invariants/FactorialSumCongruences.t_divisor_closure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If d divides a positive n, then d is positive and n−1 differs from d−1 by a multiple of d. Periodicity transports divisibility from the former index to the latter. This is the first closure property in the comments to OEIS A064383.

**Theorem 1.3 (Closure under coprime products).**

$$0 < a \land 0 < b \land \gcd(a,b) = 1 \land a \mid \operatorname{T}\left(a - 1\right) \land b \mid \operatorname{T}\left(b - 1\right) \Rightarrow a \cdot b \mid \operatorname{T}\left(a \cdot b - 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Invariants/FactorialSumCongruences.t_coprime_product_closure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Periodicity transports each factor's divisibility condition to the index ab−1. Coprimality then gives divisibility by ab, as stated in OEIS A064383.

**Definition 1.4 (The alternating factorial sum).**

$$\operatorname{A}\left(n\right) = \sum_{0 \le k < n} (-1)^{k} k!$$

*Formalization.* `D5/S1/Recurrence/Invariants/FactorialSumCongruences.alternatingFactorialSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The terms start at 0!, and consecutive terms alternate in sign.

**Theorem 1.5 (Alternating factorial residue).**

$$0 < n \Rightarrow \operatorname{T}\left(n - 1\right) \equiv \operatorname{A}\left(n\right) \pmod{n}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Invariants/FactorialSumCongruences.t_modEq_alternating_factorial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unrolling the recurrence gives a sum of falling factorials. Modulo n, the factors n−1 through n−k have residues −1 through −k, giving the alternating factorial sum. This is Sondow and Schalm, arXiv:0709.0671v3, Lemma 5.2.

**Definition 1.6 (The prime set A064384).**

$$p \in B \Leftrightarrow \operatorname{Prime}(p) \land p \mid \operatorname{A}\left(p\right)$$

*Formalization.* `D5/S1/Recurrence/Invariants/FactorialSumCongruences.a064384` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The defining condition in OEIS A064384 uses integer divisibility of the alternating factorial sum at a prime index.

**Theorem 1.7 (The A064384 prime criterion).**

$$\operatorname{Prime}(p) \Rightarrow (p \in B \Leftrightarrow p \mid \operatorname{T}\left(p - 1\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Invariants/FactorialSumCongruences.mem_a064384_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a prime p, the factorial congruence identifies the alternating sum and T(p−1) modulo p, so their vanishing residues are equivalent.

## References

- Truth anchor: `D5/S1/Recurrence/Invariants/FactorialSumCongruences.a064384`
- Truth anchor: `D5/S1/Recurrence/Invariants/FactorialSumCongruences.alternatingFactorialSum`
- Truth anchor: `D5/S1/Recurrence/Invariants/FactorialSumCongruences.mem_a064384_iff`
- Truth anchor: `D5/S1/Recurrence/Invariants/FactorialSumCongruences.t_coprime_product_closure`
- Truth anchor: `D5/S1/Recurrence/Invariants/FactorialSumCongruences.t_divisor_closure`
- Truth anchor: `D5/S1/Recurrence/Invariants/FactorialSumCongruences.t_modEq_alternating_factorial`
- Truth anchor: `D5/S1/Recurrence/Invariants/FactorialSumCongruences.t_periodic`
- Dependency: [D5/S1/Recurrence/Invariants/SelfReferentialQuotientFirstOccurrence](SelfReferentialQuotientFirstOccurrence.md)

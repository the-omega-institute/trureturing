# Rank, Period and Zero Counts of the K-Fibonacci Recurrence

## Abstract

The least positive rank and period of the K-Fibonacci recurrence obey least common multiple laws for arbitrary positive moduli. Their quotient counts the zero residues.

Write F(K, j) for the integer recurrence with initial values zero and one and next term K times the preceding term plus the term before it. The Lucas parameter pair modulo m is p = K and q = minus one. EntryPoint is its least positive zero index and MatrixPeriod is the order of its invertible companion matrix. Congruences are taken in the indicated residue ring.

**Definition 1.1 (The rank of apparition).**

$$\forall K \in \mathbb{Z}, m \in \mathbb{N},\; \operatorname{rank}\left(K, m\right) = \operatorname{entryPoint}\left(\operatorname{res}\left(K, m\right), -1\right)$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The Lucas zero-index description supplies the rank.

**Definition 1.2 (The period).**

$$\forall K \in \mathbb{Z}, m \in \mathbb{N},\; \operatorname{period}\left(K, m\right) = \operatorname{matrixPeriod}\left(\operatorname{res}\left(K, m\right), -1\right)$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.period` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The matrix powers determine the consecutive residues of the recurrence.

**Definition 1.3 (Zeros in the first period block).**

$$\forall K \in \mathbb{Z}, m \in \mathbb{N},\; \operatorname{omegaCount}\left(K, m\right) = \operatorname{card}\left(\{j \in \operatorname{Ico}\left(0, \operatorname{period}\left(K, m\right)\right) \mid \operatorname{F}\left(K, j\right) \equiv 0 \pmod{m}\}\right)$$

*Formalization.* `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The half-open interval includes index zero and excludes the first return.

**Theorem 1.4 (Least positive zero index and shift).**

$$\forall K \in \mathbb{Z}, m \in \mathbb{N},\; 0 < m \Rightarrow (\operatorname{IsLeast}\left(\{j \in \mathbb{N} \mid 0 < j \land \operatorname{F}\left(K, j\right) \equiv 0 \pmod{m}\}, \operatorname{rank}\left(K, m\right)\right) \land \operatorname{IsLeast}\left(\{t \in \mathbb{N} \mid 0 < t \land (\forall j \in \mathbb{N},\; \operatorname{F}\left(K, j + t\right) \equiv \operatorname{F}\left(K, j\right) \pmod{m})\}, \operatorname{period}\left(K, m\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank_period_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

Induction identifies the integer recurrence modulo m with the Lucas sequence. The first two values detect a period because the companion power is the identity exactly when those two values return to zero and one. A positive modulus gives a finite group of companion units, including at modulus one.

**Theorem 1.5 (Least common multiples of moduli).**

$$\forall K \in \mathbb{Z}, m \in \mathbb{N}, n \in \mathbb{N},\; \operatorname{rank}\left(K, \operatorname{lcm}\left(m, n\right)\right) = \operatorname{lcm}\left(\operatorname{rank}\left(K, m\right), \operatorname{rank}\left(K, n\right)\right) \land \operatorname{period}\left(K, \operatorname{lcm}\left(m, n\right)\right) = \operatorname{lcm}\left(\operatorname{period}\left(K, m\right), \operatorname{period}\left(K, n\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank_period_lcm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

A congruence modulo the least common multiple holds exactly when it holds modulo both moduli. Apply this to each zero index and to each shift. Both conditions are divisibility by the corresponding rank or period, so their conjunction is divisibility by its least common multiple. This proves the two laws stated in Theorem 4.3.

**Theorem 1.6 (The period-to-rank quotient).**

$$\forall K \in \mathbb{Z}, m \in \mathbb{N},\; 0 < m \Rightarrow \operatorname{omegaCount}\left(K, m\right) = \frac{\operatorname{period}\left(K, m\right)}{\operatorname{rank}\left(K, m\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount_eq_div` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

The period is a zero index and therefore a multiple of the rank. Exactly one index in each consecutive block of rank-many indices is a multiple of the rank. This gives the quotient in Theorem 4.2.

## References

- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount_eq_div`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.period`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank_period_lcm`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank_period_spec`
- Dependency: [D5/S1/Recurrence/LucasCompanion](../../../S1/Recurrence/LucasCompanion.md)
- Dependency: [D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation](BenfieldLippardPisanoInfiniteRangeRefutation.md)

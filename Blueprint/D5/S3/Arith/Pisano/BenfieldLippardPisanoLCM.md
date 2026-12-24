# Rank, Period and Zero Counts of the K-Fibonacci Recurrence

## Abstract

The least positive rank and period of the K-Fibonacci recurrence obey least common multiple laws for arbitrary positive moduli. Their quotient counts the zero residues and gives a criterion for one zero in the combined period.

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

**Theorem 1.7 (The combined zero count).**

$$\forall K \in \mathbb{Z}, m \in \mathbb{N}, n \in \mathbb{N},\; 0 < m \land 0 < n \land \operatorname{omegaCount}\left(K, m\right) = 1 \Rightarrow \operatorname{omegaCount}\left(K, \operatorname{lcm}\left(m, n\right)\right) = \frac{\operatorname{lcm}\left(\operatorname{rank}\left(K, m\right), \operatorname{omegaCount}\left(K, n\right) \cdot \operatorname{rank}\left(K, n\right)\right)}{\operatorname{lcm}\left(\operatorname{rank}\left(K, m\right), \operatorname{rank}\left(K, n\right)\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount_lcm_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

Let a and b be the ranks modulo m and n, and let w be the zero count modulo n. If the zero count modulo m is one, the periods are a and w times b. The least common multiple laws for the periods and ranks give the quotient.

**Theorem 1.8 (When the combined period has one zero).**

$$\forall K \in \mathbb{Z}, m \in \mathbb{N}, n \in \mathbb{N},\; 0 < m \land 0 < n \land \operatorname{omegaCount}\left(K, m\right) = 1 \land (\operatorname{omegaCount}\left(K, n\right) = 2 \lor \operatorname{omegaCount}\left(K, n\right) = 4) \Rightarrow (\operatorname{omegaCount}\left(K, \operatorname{lcm}\left(m, n\right)\right) = 1 \Leftrightarrow \operatorname{v2}\left(\operatorname{rank}\left(K, n\right)\right) + \operatorname{v2}\left(\operatorname{omegaCount}\left(K, n\right)\right) \le \operatorname{v2}\left(\operatorname{rank}\left(K, m\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount_lcm_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Brennan Benfield, Oliver Lippard (2025). *Connecting Zeros in Pisano Periods to Prime Factors of K-Fibonacci Numbers*. URL: <https://arxiv.org/abs/2407.20048v2>.

*Commentary.*

Write v2 for the exponent of two in a positive integer. The denominator divides the numerator because b divides w times b. The quotient is one exactly when w times b divides the least common multiple of a and b. For w equal to two or four, all odd-prime exponents already fit. At two, the required exponent v2(b) + v2(w) exceeds v2(b), so the first rank must supply it. This answers Question 4.32 by taking even K and at least one even modulus. The criterion holds for all integer K and positive moduli, including overlapping moduli and modulus one.

For K = 2 and moduli 4 and 10, the ranks are 4 and 6, the periods are 4 and 12, and the zero indices in those periods are {0} and {0, 6}. Modulo 20 the period is 12 with zero index {0}. For moduli 2 and 10, the first rank and period are both 2, and the first period has zero index {0}. The exponent of two in the first rank is then 1, below the required 2. The combined modulus is 10 and its period has two zeros.

## References

- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount_eq_div`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount_lcm_eq`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.omegaCount_lcm_eq_one_iff`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.period`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank_period_lcm`
- Truth anchor: `D5/S3/Arith/Pisano/BenfieldLippardPisanoLCM.rank_period_spec`
- Dependency: [D5/S1/Recurrence/LucasCompanion](../../../S1/Recurrence/LucasCompanion.md)
- Dependency: [D5/S3/Arith/Pisano/BenfieldLippardPisanoInfiniteRangeRefutation](BenfieldLippardPisanoInfiniteRangeRefutation.md)

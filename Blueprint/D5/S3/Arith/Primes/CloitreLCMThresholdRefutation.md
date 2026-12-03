# Cloitre's permanent 1-hit stock threshold

## Abstract

The least permanent 1-hit stock threshold at modulus two is four.

**Definition 1.1 (Eligible primes).**

$$\forall p \in \mathbb{N},\; \forall m \in \mathbb{N},\; \forall q \in \mathbb{N},\; (q \in \operatorname{eligiblePrimes}\left(p, m\right)) \Leftrightarrow ((q \le m) \land ((\operatorname{Prime}\left(q\right)) \land ((q \ne 3) \land (p \mid q + 1))))$$

*Formalization.* `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.eligiblePrimes` (`✓ std3`).

*Citation.* Benoît Cloitre (2026). *Primes in LCM recurrences*. DOI: [10.48550/arXiv.2510.18891](https://doi.org/10.48550/arXiv.2510.18891). URL: <https://arxiv.org/abs/2510.18891v3>.

*Commentary.*

Definition 3.5 counts primes up to and including m, excludes 3, and requires the residue −1 modulo p. Divisibility of q+1 expresses that residue.

**Definition 1.2 (The 1-hit stock).**

$$\forall p \in \mathbb{N},\; \forall m \in \mathbb{N},\; \operatorname{stock}\left(p, m\right) = \operatorname{card}\left(\operatorname{eligiblePrimes}\left(p, m\right)\right)$$

*Formalization.* `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.stock` (`✓ std3`).

*Citation.* Benoît Cloitre (2026). *Primes in LCM recurrences*. DOI: [10.48550/arXiv.2510.18891](https://doi.org/10.48550/arXiv.2510.18891). URL: <https://arxiv.org/abs/2510.18891v3>.

*Commentary.*

The stock is the cardinality of the eligible finset. Each eligible prime contributes one.

**Definition 1.3 (Permanent threshold admissibility).**

$$\forall p \in \mathbb{N},\; \forall t \in \mathbb{N},\; (\operatorname{Admissible}\left(p, t\right)) \Leftrightarrow ((1 \le t) \land (\forall k \in \mathbb{N},\; (t \le k) \Rightarrow (k \le \operatorname{stock}\left(p, p^{k} - 1\right))))$$

*Formalization.* `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.Admissible` (`✓ std3`).

*Citation.* Benoît Cloitre (2026). *Primes in LCM recurrences*. DOI: [10.48550/arXiv.2510.18891](https://doi.org/10.48550/arXiv.2510.18891). URL: <https://arxiv.org/abs/2510.18891v3>.

*Commentary.*

Definition 5.1 takes the least positive t for which every checkpoint p^k−1 with k at least t has stock at least k.

**Definition 1.4 (The universal threshold bound).**

$$(claim) \Leftrightarrow (\forall p \in \mathbb{N},\; (\operatorname{Prime}\left(p\right)) \Rightarrow (\exists t \in \mathbb{N},\; (t \le 3) \land (\operatorname{Admissible}\left(p, t\right))))$$

*Formalization.* `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.claim` (`✓ std3`).

*Citation.* Benoît Cloitre (2026). *Primes in LCM recurrences*. DOI: [10.48550/arXiv.2510.18891](https://doi.org/10.48550/arXiv.2510.18891). URL: <https://arxiv.org/abs/2510.18891v3>.

*Commentary.*

Section 7.4 asks whether the least threshold is at most three for all primes. This is equivalent to each prime having an admissible threshold at most three.

**Theorem 1.5 (The least threshold at two is four).**

$$\forall t \in \mathbb{N},\; (\operatorname{Admissible}\left(2, t\right)) \Leftrightarrow (4 \le t)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.admissible_two_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Benoît Cloitre (2026). *Primes in LCM recurrences*. DOI: [10.48550/arXiv.2510.18891](https://doi.org/10.48550/arXiv.2510.18891). URL: <https://arxiv.org/abs/2510.18891v3>.

*Commentary.*

At exponent three the eligible primes are 5 and 7. At exponent four they are 5, 7, 11 and 13. For each k ≥ 4, Bertrand's postulate at 2^k−1 gives a prime strictly above that checkpoint and at most 2(2^k−1), strictly below the next checkpoint. This prime exceeds 3 and is odd, so it is eligible at the next checkpoint. The earlier eligible primes remain, giving strict finset inclusion and at least one additional hit. Induction proves the stock bound for every k ≥ 4, establishing the value listed as a numerical candidate in Remark 5.4.

**Theorem 1.6 (The universal bound fails at two).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/cloitre-2026-lcm-permanent-threshold-three` (refuted) by `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cloitre-2026-lcm-permanent-threshold-three","declaration_gid":"D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Benoît Cloitre (2026). *Primes in LCM recurrences*. DOI: [10.48550/arXiv.2510.18891](https://doi.org/10.48550/arXiv.2510.18891). URL: <https://arxiv.org/abs/2510.18891v3>.

*Commentary.*

For p=2, every proposed threshold at most three requires at least three hits at exponent three, where the stock is two.

## References

- Truth anchor: `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.Admissible`
- Truth anchor: `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.admissible_two_iff`
- Truth anchor: `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.claim`
- Truth anchor: `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.eligiblePrimes`
- Truth anchor: `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.result`
- Truth anchor: `D5/S3/Arith/Primes/CloitreLCMThresholdRefutation.stock`

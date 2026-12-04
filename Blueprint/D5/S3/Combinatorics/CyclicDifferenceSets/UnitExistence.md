# Projection moments and the unit count

## Abstract

Projection moments and the unit count.

**Theorem 1.1 (Projection moments and the unit count).**

$$\forall v \in \mathbb{N}, 0 < v \Rightarrow \forall q \in \mathbb{N}, \forall D \in \operatorname{Finset}\left(\operatorname{ZMod}\left(v\right)\right), \operatorname{OrderData}\left(v, q, D\right) \Rightarrow \operatorname{LowerBound}\left(v, q\right) \le \operatorname{Units}\left(D\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CyclicDifferenceSets/UnitExistence.unit_count_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Boris Alexeev; Dustin G. Mixon (2025). *Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof*. DOI: [10.48550/arXiv.2510.19804](https://doi.org/10.48550/arXiv.2510.19804). URL: <https://arxiv.org/abs/2510.19804v2>.

*Commentary.*

OrderData(v,q,D) means v = q² + q + 1, |D| = q + 1, and each nonzero residue modulo v occurs exactly once as an ordered difference of members of D. Units(D) counts the members invertible modulo v.

For any positive divisor m of v, write n(i) for the numbers of members projecting to the classes modulo m. The sum of n(i)² counts the ordered pairs with difference in the kernel of projection. It equals k + v/m − 1, the planar case of Baumert–Gordon Theorem 3.1, equation (5), which they credit to Baumert’s Lemma 3.8. The centered second moment is q(1 − 1/m). For m > 1, Cauchy–Schwarz applied to the m − 1 other classes bounds the zero-class discrepancy by (1 − 1/m)√q because all the deviations sum to zero.

Let P be the distinct prime factors of v and let r = |P|. LowerBound(v,q) is (q + 1) times the product of 1 − 1/p over p in P, minus (2ʳ − 1)√q. Inclusion–exclusion over the classes divisible by individual primes proves this bound. The intersections correspond to projecting modulo the products of the participating primes.

Writing S for the sum of 1/p over P, the union bound also gives at most (q + 1)S + (r − S)√q nonunits. A strict upper bound below q + 1 supplies a unit.

## References

- Truth anchor: `D5/S3/Combinatorics/CyclicDifferenceSets/UnitExistence.unit_count_lower`

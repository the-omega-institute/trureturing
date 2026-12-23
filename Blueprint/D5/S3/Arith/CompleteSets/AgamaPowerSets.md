# Complete sets of integer powers

## Abstract

A finite set of positive powers of an integer is complete exactly in the singleton and exceptional cases.

**Definition 1.1 (The finite set of positive powers).**

$$\forall r: \mathbb{Z}, n: \mathbb{N}, \operatorname{powerSet}\left(r, n\right) = \{r^{i} \mid 1 \le i \le n\}$$

*Formalization.* `D5/S3/Arith/CompleteSets/AgamaPowerSets.powerSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both arXiv versions ask in Question 1, “Does there exist complete sets of the form {r, r², r³, …, rⁿ}?” Definition 3.1 calls an integer set complete when its product is an integer multiple of its sum. The finite image counts a repeated power only once. [ArXiv v1, §5](https://arxiv.org/pdf/1802.05124v1#page=6) · [ArXiv v2, Definitions 2.1 and 3.1 and §5](https://arxiv.org/pdf/1802.05124v2#page=6)

**Theorem 1.2 (Classification for positive length).**

$$\forall r: \mathbb{Z}, n: \mathbb{N}, 1 \le n \Rightarrow (\operatorname{Complete}\left(\operatorname{powerSet}\left(r, n\right)\right) \iff n = 1 \lor r = 0 \lor r = 1 \lor (r = -2 \land n = 2))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaPowerSets.complete_powerSet_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n = 1, r = 0, or r = 1 the set is a singleton. For r = −1 and n ≥ 2 the set is {−1, 1}, with sum zero and product −1. The exceptional set {−2, 4} has product −8 and sum 2.

When |r| > 1, distinct exponents give distinct powers. If S is the sum from exponent 0 through n−1, then the set sums to rS, and its product is a power of r. Since S is congruent to 1 modulo r, completeness forces S to be a unit. The identity S(r−1) = rⁿ−1 then gives rⁿ = r or rⁿ = 2−r. For n ≥ 2 the first case contradicts growth in absolute value. The second gives |r|² ≤ |r|ⁿ ≤ |r|+2, hence |r| = 2 and n = 2. Substitution gives r = −2.

For positive bases the geometric quotient is a generalized repunit. The Nagell–Ljunggren equation asks when that quotient is a perfect power. Here coprimality forces the quotient to be a unit. [Bugeaud and Mihăilescu](https://doi.org/10.7146/math.scand.a-15038)

**Theorem 1.3 (Length zero).**

$$\forall r: \mathbb{Z}, \neg \operatorname{Complete}\left(\operatorname{powerSet}\left(r, 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CompleteSets/AgamaPowerSets.not_complete_powerSet_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At length zero the set is empty. Its product is one and its sum is zero.

## References

- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaPowerSets.complete_powerSet_iff`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaPowerSets.not_complete_powerSet_zero`
- Truth anchor: `D5/S3/Arith/CompleteSets/AgamaPowerSets.powerSet`

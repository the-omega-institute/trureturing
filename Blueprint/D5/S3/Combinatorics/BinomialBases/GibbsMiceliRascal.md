# Gibbs and Miceli's generalized Rascal recurrence

## Abstract

A sum of products of adjacent binomial minors gives the correction to the generalized Rascal recurrence. It is positive at interior entries for cutoffs j at least one, and zero at cutoff zero and at the edges.

**Definition 1.1 (Generalized Rascal number).**

$$\forall n \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \forall j \in \mathbb{Z},\; ((\left((0 \le j) \land (0 \le k)\right) \land (k \le n)) \Rightarrow (\operatorname{R}\left(n, k, j\right) = \sum_{r \in \operatorname{range}\left(\operatorname{toNat}\left(j\right) + 1\right)} ((\operatorname{choose}\left(\operatorname{toNat}\left(k\right), r\right) : \mathbb{Z}) \cdot (\operatorname{choose}\left(\operatorname{toNat}\left(n - k\right), r\right) : \mathbb{Z})))) \land ((\neg (\left((0 \le j) \land (0 \le k)\right) \land (k \le n))) \Rightarrow (\operatorname{R}\left(n, k, j\right) = 0))$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.rascal` (`✓ std3`).

*Citation.* Amelia Gibbs and Brian K. Miceli (2024). *Two Combinatorial Interpretations of Rascal Numbers*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf>.

*Commentary.*

Amelia Gibbs and Brian K. Miceli posted arXiv:2405.11045v1 on 17 May 2024. The Journal of Integer Sequences published Article 24.8.2 on 12 November 2024. The unnumbered conjecture in §4 of the preprint became Conjecture 25 in the journal.

Theorem 19 in journal §5, p. 16, counts binary words of length n with k ones and at most j adjacent ascents 01. Its proof counts exact ascent classes by two independent choices of run lengths, so the lower indices in the displayed binomial coefficients are both the summation index r. Each binomial coefficient is computed in the naturals, then included in the integers. The signed-index definition gives zero outside the triangle and also at negative cutoffs.

**Definition 1.2 (Correction from adjacent binomial minors).**

$$(\forall t \in \mathbb{N},\; \forall r \in \mathbb{N},\; \forall s \in \mathbb{N},\; \operatorname{M}\left(t, r, s\right) = (\operatorname{choose}\left(t - 1, r\right) : \mathbb{Z}) \cdot (\operatorname{choose}\left(t, s\right) : \mathbb{Z}) - (\operatorname{choose}\left(t, r\right) : \mathbb{Z}) \cdot (\operatorname{choose}\left(t - 1, s\right) : \mathbb{Z})) \land (\forall n \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \forall j \in \mathbb{Z},\; ((\left((0 \le j) \land (0 < k)\right) \land (k < n)) \Rightarrow (\operatorname{E}\left(n, k, j\right) = \operatorname{toNat}\left(\sum_{s \in \operatorname{range}\left(\operatorname{toNat}\left(j\right) + 1\right)} (\sum_{r \in \operatorname{range}\left(s\right)} (\operatorname{M}\left(\operatorname{toNat}\left(k\right), r, s\right) \cdot \operatorname{M}\left(\operatorname{toNat}\left(n - k\right), r, s\right)))\right))) \land ((\neg (\left((0 \le j) \land (0 < k)\right) \land (k < n))) \Rightarrow (\operatorname{E}\left(n, k, j\right) = 0)))$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.correction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Amelia Gibbs and Brian K. Miceli (2024). *Two Combinatorial Interpretations of Rascal Numbers*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf>.

*Commentary.*

For the interior correction use adjacent rows t−1 and t of Pascal's triangle. The minor M has columns r and s in increasing order. For positive t and r less than s, multiplying M by t gives the product of s−r and the two entries in row t. This identity holds even outside binomial support. The resulting minor is nonnegative and M(t,0,1) equals one. The sum of products of minors is therefore nonnegative in the interior, making conversion from the integers to the naturals exact there.

**Theorem 1.3 (Amended product identity, interior quotient and weighted correction).**

$$\left(\left(\left((\forall n \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \forall j \in \mathbb{Z},\; (\left(\left((2 \le n) \land (0 \le k)\right) \land (k \le n)\right) \land (0 \le j)) \Rightarrow (\operatorname{R}\left(n, k, j\right) \cdot \operatorname{R}\left(n - 2, k - 1, j\right) = \operatorname{R}\left(n - 1, k, j\right) \cdot \operatorname{R}\left(n - 1, k - 1, j\right) + (\operatorname{E}\left(n, k, j\right) : \mathbb{Z}))) \land (\forall n \in \mathbb{Z},\; \forall j \in \mathbb{Z},\; ((2 \le n) \land (0 \le j)) \Rightarrow (\left(\left((\operatorname{R}\left(n - 2, -1, j\right) = 0) \land (\operatorname{R}\left(n - 2, n - 1, j\right) = 0)\right) \land (\operatorname{E}\left(n, 0, j\right) = 0)\right) \land (\operatorname{E}\left(n, n, j\right) = 0)))\right) \land (\forall n \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \forall j \in \mathbb{Z},\; (\left((1 \le k) \land (k < n)\right) \land (0 \le j)) \Rightarrow (\left((0 < \operatorname{R}\left(n - 2, k - 1, j\right)) \land ((\operatorname{R}\left(n, k, j\right) : \mathbb{Q}) = \frac{(\operatorname{R}\left(n - 1, k, j\right) : \mathbb{Q}) \cdot (\operatorname{R}\left(n - 1, k - 1, j\right) : \mathbb{Q}) + (\operatorname{E}\left(n, k, j\right) : \mathbb{Q})}{(\operatorname{R}\left(n - 2, k - 1, j\right) : \mathbb{Q})})\right) \land (k \cdot (n - k) \cdot (\operatorname{E}\left(n, k, j\right) : \mathbb{Z}) = \sum_{s \in \operatorname{range}\left(\operatorname{toNat}\left(j\right) + 1\right)} (\sum_{r \in \operatorname{range}\left(s\right)} (((s : \mathbb{Z}) - (r : \mathbb{Z}))^{2} \cdot (\operatorname{choose}\left(\operatorname{toNat}\left(k\right), r\right) : \mathbb{Z}) \cdot (\operatorname{choose}\left(\operatorname{toNat}\left(k\right), s\right) : \mathbb{Z}) \cdot (\operatorname{choose}\left(\operatorname{toNat}\left(n - k\right), r\right) : \mathbb{Z}) \cdot (\operatorname{choose}\left(\operatorname{toNat}\left(n - k\right), s\right) : \mathbb{Z}))))))\right) \land (\forall n \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \forall j \in \mathbb{Z},\; (\left((1 \le k) \land (k < n)\right) \land (1 \le j)) \Rightarrow (0 < \operatorname{E}\left(n, k, j\right)))\right) \land (\forall n \in \mathbb{Z},\; \forall k \in \mathbb{Z},\; \operatorname{E}\left(n, k, 0\right) = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.result` (`✓ std3`). ∎

*Resolves.* `Problems/gibbs-miceli-2024-amended-rascal-recurrence` (proved) by `D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"gibbs-miceli-2024-amended-rascal-recurrence","declaration_gid":"D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Amelia Gibbs and Brian K. Miceli (2024). *Two Combinatorial Interpretations of Rascal Numbers*. URL: <https://cs.uwaterloo.ca/journals/JIS/VOL27/Miceli/miceli9.pdf>.

*Commentary.*

Apply the order-two Cauchy–Binet identity to adjacent binomial rows of sizes k−1, k and n−k−1, n−k, truncated at j. The paired determinant expansion gives the correction. At cutoff zero the sum over pairs is empty, so the correction vanishes. The pair (0,1) contributes one for every j at least one. The zero-index term of the denominator's binomial sum gives a lower bound of one. Multiplying each minor by its positive row size gives the weighted binomial formula.

In journal §5, p. 20, Conjecture 25 prints the quotient for n at least two, both endpoints included, and j at least one. At k=0 the denominator uses column −1, and at k=n it uses column n−1 in row n−2. The zero extension makes both denominators zero for every such n and j. Thus the printed quotient is undefined at either endpoint for every correction. At each endpoint one factor of the parent product is also zero and the correction is zero. The amended identity gives the product equation throughout the triangle for every nonnegative cutoff. It gives the rational quotient and weighted correction for the same cutoffs on the interior. Positive interior correction requires j at least one. At cutoff zero the correction vanishes for every signed row and column.

This is an identity between adjacent entries at a fixed cutoff. The generalized row-sum conjecture of Gregory, Kronholm and White is the separate result proved in Gibbs and Miceli's Corollary 21.

## References

- Truth anchor: `D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.correction`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.rascal`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal.result`

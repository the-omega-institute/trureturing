# Sun’s diagonal binomial nondivisibility question

## Abstract

Every diagonal parameter k ≥ 3 has a positive binomial nondivisibility witness.

**Definition 1.1 (The positive-witness assertion).**

$$\forall k \in \mathbb{N},\; 3 \le k \Rightarrow \left(\exists n \in \mathbb{N},\; 0 < n \land \left(\neg (\left(k - 1\right) \cdot n + 1 \mid \operatorname{choose}\left(k^{2} \cdot n, k \cdot n\right))\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.claim` (`✓ std3`).

*Citation.* Yuqing He, Pingzhi Yuan (2024). *Results on some conjectures about binomial coefficients*. URL: <https://bulletin.ssmr.ro/pdf/67-4/articol_4.pdf>.

*Commentary.*

The remark after He and Yuan’s Theorem 1.9 asks for this witness for every integer k at least three. The function choose(a, b) denotes the binomial coefficient with upper index a and lower index b.

**Theorem 1.2 (A positive witness for each parameter).**

$$\forall k \in \mathbb{N},\; 3 \le k \Rightarrow \left(\exists n \in \mathbb{N},\; 0 < n \land \left(\neg (\left(k - 1\right) \cdot n + 1 \mid \operatorname{choose}\left(k^{2} \cdot n, k \cdot n\right))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.result` (`✓ std3`). ∎

*Resolves.* `Problems/sun-diagonal-binomial-nondivisibility` (proved) by `D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sun-diagonal-binomial-nondivisibility","declaration_gid":"D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Yuqing He, Pingzhi Yuan (2024). *Results on some conjectures about binomial coefficients*. URL: <https://bulletin.ssmr.ro/pdf/67-4/articol_4.pdf>.

*Commentary.*

Among the terms (k−1)t+1 with 1 ≤ t ≤ k+1, some prime p > k+1 occurs. Otherwise deleting an index of maximal valuation for each prime leaves a product that divides k! by the index differences and exceeds k! by comparison with the initial terms. The last term is k², so the prime occurs at some t ≤ k.

For every positive multiple e of the totient of k−1, Euler’s theorem makes n=(pᵉ−1)/(k−1) a positive integer. The lowest base-p residues of kn and k(k−1)n sum to less than p. Their sum as integers is below pᵉ⁺¹, so Kummer’s formula gives at most e−1 carries. The divisor equals pᵉ, which proves nondivisibility. Taking e equal to the totient supplies the asserted witness.

## References

- Truth anchor: `D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.claim`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility.result`

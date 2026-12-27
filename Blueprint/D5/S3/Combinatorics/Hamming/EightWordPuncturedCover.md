# Eight radius-two balls miss two points of the 8-cube

## Abstract

Eight Hamming balls of radius two never cover the binary 8-cube with one point removed.

Points of F_2^8 are binary words of length 8, and d_H is the Hamming distance, the number of coordinates in which two words differ. A ball of radius 2 around a word holds 1 + 8 + 28 = 37 words, and eight balls hold at most 296 ≥ 255 words, so counting alone does not exclude a cover of F_2^8 minus one point.

**Definition 1.1 (Eight words covering all points but one).**

$$\operatorname{claim} \Leftrightarrow (\exists (c_{i} \in \mathbb{F}_{2}^{8})_{{1 \le i \le 8}}, \exists \sigma \in \mathbb{F}_{2}^{8}, \forall x \in \mathbb{F}_{2}^{8}, x \neq \sigma \Rightarrow \exists i, d_{H}(x, c_{i}) \le 2)$$

*Formalization.* `D5/S3/Combinatorics/Hamming/EightWordPuncturedCover.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The claim asks for eight words c_1, …, c_8 and a point σ such that every word other than σ lies within Hamming distance 2 of some c_i.

**Theorem 1.2 (No such eight words exist).**

$$\neg (\exists (c_{i} \in \mathbb{F}_{2}^{8})_{{1 \le i \le 8}}, \exists \sigma \in \mathbb{F}_{2}^{8}, \forall x \in \mathbb{F}_{2}^{8}, x \neq \sigma \Rightarrow \exists i, d_{H}(x, c_{i}) \le 2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/EightWordPuncturedCover.result` (`✓ std3`). ∎

*Citation.* Patric R. J. Östergård and William D. Weakley (2000). *Classification of binary covering codes*. URL: <https://users.aalto.fi/~pat/8-2-12.html>.

*Commentary.*

The minimum size K(8,2) of a binary code of length 8 and covering radius 2 is 12; Östergård and Weakley list all 277 optimal codes. Eight words covering every point but σ, together with σ, would be such a code with nine words, so the statement follows from that value.

The proof here is a kernel-checked search. Translate σ to 0 and sort the words. For k ≤ 6 and a prefix u in F_2^k, the points with prefix u other than 0 must be covered, and a ball whose centre prefix is at distance t from u meets that fibre in at most V(8−k, 2−t) points, where V(m, ρ) is the number of words of length m of weight at most ρ. Going one coordinate at a time, the sorted lists of eight prefixes that pass these counting inequalities are listed explicitly. For each listed list and each of the 256 ways to extend it by one column, the certificate names a failing prefix pattern, or shows the extension unsorted, or finds it at the next level. No list survives at length 6.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/EightWordPuncturedCover.claim`
- Truth anchor: `D5/S3/Combinatorics/Hamming/EightWordPuncturedCover.result`

# Sun’s Circular Coprime Permutation Conjecture

## Abstract

Every permitted size has a circular permutation with fixed endpoints and adjacent sums coprime to both neighbouring moduli.

**Theorem 1.1 (Conjecture 3.9 of Zhi-Wei Sun).**

Lean statement: `D5/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/sun-2013-circular-coprime-permutation` (proved) by `D5/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sun-2013-circular-coprime-permutation","declaration_gid":"D5/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Zhi-Wei Sun (2013). *Some new problems in additive combinatorics*. DOI: [10.48550/arXiv.1309.1679](https://doi.org/10.48550/arXiv.1309.1679). URL: <https://arxiv.org/abs/1309.1679>.

*Commentary.*

For every positive integer n other than 2 and 4, there is a permutation of 0 through n with first label 0 and last label n. Each of its n + 1 cyclic adjacent sums is coprime to both n − 1 and n + 1. The equivalence on Fin (n + 1) lists every label exactly once, and finRotate includes the edge from the last position to the first.

For n = 1, the permutation (0, 1) gives two sums of 1, coprime to 0 and 2. For larger odd n, the proof follows Sun’s two alternating constructions in Remark 3.9(ii). The first applies when 3 does not divide n + 1. In the remaining odd class, 3 does not divide n − 1 and the second applies.

For even n, the repository construction starts from six paths at n = 6, 8, 10, 12, 14, 16. To extend from n to N = n + 12, shift every old label by six and insert the remaining labels at the two ends. The interior offsets of adjacent sums from N stay in {−3, −2, 0, 3}, with +2 allowed when N is divisible by three. When n is 2 modulo 3, reverse the path and complement each label to exchange the signs of the offsets while preserving the endpoints. The resulting sums are coprime to both moduli, and the closing sum is n.

The claim uses the moduli n ± 1 from Conjecture 3.9. Remark 3.9(i) separately asks about 2n ± 1. [Conjecture and Remark 3.9](https://arxiv.org/pdf/1309.1679v9#page=12) · [Problem dossier](../../../../../Problems/sun-2013-circular-coprime-permutation.md)

## References

- Truth anchor: `D5/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation.result`

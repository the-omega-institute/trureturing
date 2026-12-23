# Cancellation in Watson’s signed divisor count

## Abstract

A weighted divisor count at each degree 8n+6 cancels twice its Lambert convolution modulo four.

**Definition 1.1 (Signed count).**

Lean statement: `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.signed`

*Formalization.* `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.signed` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui (2026). *On congruence conjectures of Andrews and Bachraoui*. DOI: [10.48550/arXiv.2604.02239](https://doi.org/10.48550/arXiv.2604.02239). URL: <https://arxiv.org/abs/2604.02239v1>.

*Commentary.*

For i and j from zero through K subtract i(i+1) and 3j²+3j+1 from K. If the remainder is positive and divisible by 2j+1, include one for even j and minus one for odd j.

**Definition 1.2 (Lambert convolution).**

Lean statement: `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.correction`

*Formalization.* `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.correction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui (2026). *On congruence conjectures of Andrews and Bachraoui*. DOI: [10.48550/arXiv.2604.02239](https://doi.org/10.48550/arXiv.2604.02239). URL: <https://arxiv.org/abs/2604.02239v1>.

*Commentary.*

Sum the signed count at K−4ab over ordered positive integers a and b with 4ab at most K.

**Theorem 1.3 (Divisibility by four).**

Lean statement: `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui (2026). *On congruence conjectures of Andrews and Bachraoui*. DOI: [10.48550/arXiv.2604.02239](https://doi.org/10.48550/arXiv.2604.02239). URL: <https://arxiv.org/abs/2604.02239v1>.

*Commentary.*

For every natural number n set K equal to 8n+6. Four divides the signed count at K plus twice the correction at K. Encode the count by odd triples with ad+b²=K. Negative d cancels with the term indexed by (−d,−a,b). Positive factor pairs with a less than d correspond to fixed points of Zagier’s involution. Two coordinate exchanges reduce their parity to the count of positive solutions of 2b²+4z²=K with odd b. The correction has the same parity.

## References

- Truth anchor: `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.correction`
- Truth anchor: `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.result`
- Truth anchor: `D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount.signed`
- Dependency: [D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour](OmegaOddModFour.md)

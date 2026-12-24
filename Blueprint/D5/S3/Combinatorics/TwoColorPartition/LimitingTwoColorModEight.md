# The limiting two-color partition congruence modulo eight

## Abstract

Every coefficient of degree 8n+6 in the limiting two-color partition series is divisible by eight.

**Theorem 1.1 (The second congruence of Andrews and El Bachraoui).**

Lean statement: `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModEight.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModEight.result` (`✓ std3`). ∎

*Citation.* Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui (2026). *On congruence conjectures of Andrews and Bachraoui*. DOI: [10.48550/arXiv.2604.02239](https://doi.org/10.48550/arXiv.2604.02239). URL: <https://arxiv.org/abs/2604.02239v1>.

*Commentary.*

For every natural number n the coefficient c(8n+6) is congruent to zero modulo eight. Theorem 1.5 of Banerjee, Bringmann and El Bachraoui proves this conjecture. Their transform gives twice the main coefficient at 8n+5 plus the shifted omega coefficient at 8n+6. A weighted telescope and an involution on positive odd triples with x²+2yz=8m+3 and x distinct from y show that the main coefficient at 4m+1 is divisible by four. Watson’s expansion, the triangular identity of Gauss and cancellation of the signed divisor count give divisibility by eight for the shifted omega coefficient.

## References

- Truth anchor: `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModEight.result`
- Dependency: [D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour](LimitingTwoColorModFour.md)
- Dependency: [D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount](OmegaZagierCount.md)

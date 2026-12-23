# A congruence for the limiting two-color partition series

## Abstract

The coefficient of degree 8n+4 in the limiting two-color partition series is divisible by four for every natural number n.

**Definition 1.1 (Finite coefficient extraction).**

Lean statement: `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour.cCoeff`

*Formalization.* `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour.cCoeff` (`✓ std3`).

*Citation.* Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui (2026). *On congruence conjectures of Andrews and Bachraoui*. DOI: [10.48550/arXiv.2604.02239](https://doi.org/10.48550/arXiv.2604.02239). URL: <https://arxiv.org/abs/2604.02239v1>.

*Commentary.*

For each natural number N, sum the coefficients of degree N over k from zero through N. The kth summand starts with q to the power 2k+1. For j from zero through N multiply by one plus q to the power 2k+2+2j and divide by the square of one minus q to the power 2k+1+2j. Each omitted factor is one through degree N.

**Theorem 1.2 (Divisibility by four).**

Lean statement: `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour.result` (`✓ std3`). ∎

*Citation.* Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui (2026). *On congruence conjectures of Andrews and Bachraoui*. DOI: [10.48550/arXiv.2604.02239](https://doi.org/10.48550/arXiv.2604.02239). URL: <https://arxiv.org/abs/2604.02239v1>.

*Commentary.*

For every natural number n, cCoeff at 8n+4 is congruent to zero modulo four. Theorem 1.4 of Banerjee, Bringmann and El Bachraoui gives the congruence. In this formalization a telescoping sum in a truncated series ring isolates the mock theta contribution. Watson’s expansion and the triangular number identity of Gauss reduce the divisibility claim to one for an auxiliary coefficient congruent to twice a count modulo four. The counted terms correspond to odd integer triples with a positive first coordinate a, with a less than d+b and with ad plus the square of b equal to 4(2n+1). A fixed-point-free involution makes the count even.

## References

- Truth anchor: `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour.cCoeff`
- Truth anchor: `D5/S3/Combinatorics/TwoColorPartition/LimitingTwoColorModFour.result`
- Dependency: [D5/S3/Combinatorics/TwoColorPartition/AndrewsElBachraouiFiveReduction](AndrewsElBachraouiFiveReduction.md)

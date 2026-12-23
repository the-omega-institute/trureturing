# A congruence for the shifted mock theta series

## Abstract

The coefficient of degree 8n+4 in q times the mock theta function omega is divisible by four for every natural number n.

**Definition 1.1 (Finite coefficient extraction).**

Lean statement: `D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour.omegaCoeff`

*Formalization.* `D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour.omegaCoeff` (`✓ std3`).

*Citation.* Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui (2026). *On congruence conjectures of Andrews and Bachraoui*. DOI: [10.48550/arXiv.2604.02239](https://doi.org/10.48550/arXiv.2604.02239). URL: <https://arxiv.org/abs/2604.02239v1>.

*Commentary.*

Sum over i from zero through N. Take the coefficient of degree N in q raised to 2i(i+1)+1 divided by the squared product of one minus q raised to 2j+1 over j from zero through i.

**Theorem 1.2 (Divisibility by four).**

Lean statement: `D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour.result` (`✓ std3`). ∎

*Citation.* Koustav Banerjee, Kathrin Bringmann, Mohamed El Bachraoui (2026). *On congruence conjectures of Andrews and Bachraoui*. DOI: [10.48550/arXiv.2604.02239](https://doi.org/10.48550/arXiv.2604.02239). URL: <https://arxiv.org/abs/2604.02239v1>.

*Commentary.*

For every natural number n, four divides omegaCoeff at 8n+4. This gives the mock theta contribution required by Banerjee, Bringmann and El Bachraoui in their proof of Theorem 1.4. Watson’s expansion and the triangular number identity of Gauss reduce the divisibility claim to one for an auxiliary coefficient congruent to twice a count modulo four. The counted terms correspond to odd integer triples with a positive first coordinate a, with a less than d+b and with ad plus the square of b equal to 4(2n+1). A fixed-point-free involution makes the count even.

## References

- Truth anchor: `D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour.omegaCoeff`
- Truth anchor: `D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour.result`
- Dependency: [D5/S3/Combinatorics/TwoColorPartition/AndrewsElBachraouiFiveReduction](AndrewsElBachraouiFiveReduction.md)

# The deficit-ten physical cap law is separated from coin mixtures at order one over m

## Abstract

The deficit-ten physical cap law is separated from coin mixtures at order one over m

The anchored third-moment bound is the finite Cauchy–Schwarz inequality applied to the weighted first, second and third powers. For a>0 and a²≤b≤a, the normalized two-point mixture with weight a²/b at b/a and the rest at zero attains b²/a.

**Theorem 1.1 (Three disjoint cap blocks force an inverse-linear error).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.block_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.block_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar estimate assumes the stated first and second cap block marginals and zero target triple mass. The target inclusion-exclusion and event-to-total-variation attachment are written. The frozen pinned mask weights and total give the all-zero coin distance 207/[64(m+2)], furnishing the matching inverse-linear upper rate.

**Theorem 1.2 (Finite mixtures of independent coins have an inverse-linear block-event gap).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.finite_coin_block_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.finite_coin_block_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 6 sites take three disjoint blocks of size floor(m/3). Given finite nonnegative mixture weights and coin probabilities in [0,1], their block-hit probabilities are 1−(1−p)^l. If the errors for a hit in the first block, hits in both the first two blocks, and hits in all three blocks are at most e relative to the stated cap marginals, the finite mixture obeys e ≥ 1/(288m). This proves the coin-mixture moment premise from the actual block-hit probability of each component.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.block_margin`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation.finite_coin_block_separation`

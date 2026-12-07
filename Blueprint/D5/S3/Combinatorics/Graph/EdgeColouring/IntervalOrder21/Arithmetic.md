# Certified integer exclusion at order 21

## Abstract

Fourteen integer boxes exclude all normalized order-21 profiles at span 35.

**Theorem 1.1 (Exclusion of all six endpoints).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic.arithmetic_exclusion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic.arithmetic_exclusion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yu-Chia Lin (2026). *The Takagi Function and the Maximum Span of Interval Edge-Colorings*. DOI: [10.48550/arXiv.2612.05310](https://doi.org/10.48550/arXiv.2612.05310). URL: <https://arxiv.org/abs/2612.05310v1>.

*Commentary.*

Each box starts with the scalar intervals and all zero-inclusive widths, with one width restriction in the split cases. Each sweep preserves containment of an actual profile. Within each sweep the unit and triangular passes visit the cuts in the same direction. That direction alternates between sweeps. Each sweep then uses the four windows [3,13], [4,14], [7,17], [8,18]. The exact equalities between consecutive literal states are verified by kernel reduction on list vectors. At a terminal cut the upper bound is strictly below the lower bound. The fourteen cases cover H from 50 through 55 and the complete width domain at the selected cut.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Arithmetic.arithmetic_exclusion`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder21/Profile21](Profile21.md)

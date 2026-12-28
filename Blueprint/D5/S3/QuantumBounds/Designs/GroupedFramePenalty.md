# Truncated overlap bound for two finite families

## Abstract

A calibrated extra-vector weight bounds a positive-part sum of squared overlaps. Deviations from the cutoff give strictness.

**Theorem 1.1 (Grouped overlap lower bound and strictness).**

Lean statement: `D5/S3/QuantumBounds/Designs/GroupedFramePenalty.grouped_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/GroupedFramePenalty.grouped_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shayne Waldron (2003). *Generalized Welch Bound Equality Sequences Are Tight Frames*. DOI: [10.1109/TIT.2003.815788](https://doi.org/10.1109/TIT.2003.815788). URL: <https://www.math.auckland.ac.nz/~waldron/Preprints/Welch-bound/CLN-02-481.pdf>.

*Commentary.*

Work over an ordered field in dimension d ≥ 2. The two finite families of nonzero vectors have sizes m and b. For cutoff t with dt < 1, set a = m(1 − dt)/(d − 1). Each ordered pair with first index in the first family contributes max(0,(κ − t)/(1 − t)), where κ is the squared normalized dot product. Exclude the first-family diagonal. If 2a ≤ b, the total is at least m(a − 1). The inequality is strict whenever some cross overlap differs from t, including at 2a = b.

The trace-one rank-one operators convert squared overlaps into traces of products. The weighted frame inequality follows from Cauchy–Schwarz on the diagonal of their symmetric sum. Add one second-family vector with weight a and average the bounds over its index. Waldron's Theorem 1.3 gives the classical frame estimate over the reals and complexes. Here the symmetric-matrix estimate also allows signed weights, which permits varying the extra-vector weight in the proof.

Optimizing the variation adds d/(d − 1) times the mean squared deviation of each second-family cross-overlap sum from mt, divided by 1 − t. The deviation term is zero when the second family is empty. When a cross overlap is below t, truncation contributes strict slack. If every cross overlap is at least t and one exceeds t, one of the squared deviations is positive. An empty first family contributes zero.

The size condition bounds the coefficient of the cross sum by one. At d = 2 and t = 0, two first-family directions (1, ±1/3) and three copies of (0, 1) give 47/25, below the proposed bound of 2. The positive calibrated weight and the normalization use d ≥ 2 and dt < 1. At d = 4 and t = 1/8 the bound is m(m − 6)/6. The four-coordinate rational application uses the three-square obstruction to exclude cross overlap exactly 1/8.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/GroupedFramePenalty.grouped_bound`

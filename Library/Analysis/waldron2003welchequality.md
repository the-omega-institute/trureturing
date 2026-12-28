---
bibkey: waldron2003welchequality
authors: Shayne Waldron
year: 2003
title: Generalized Welch Bound Equality Sequences Are Tight Frames
doi: 10.1109/TIT.2003.815788
url: https://www.math.auckland.ac.nz/~waldron/Preprints/Welch-bound/CLN-02-481.pdf
claim: For at least as many real or complex vectors as the ambient dimension, with positive total energy, the squared Gram energy normalized by the squared total vector energy is at least the reciprocal of the ambient dimension.
strata_touched:
  - D5/S3/QuantumBounds/Designs/GroupedFramePenalty
license: citation-only
triage: anchor
---

# Generalized Welch inequality

Theorem 1.3 of the author's preprint states the inequality for at least as many vectors as the ambient dimension, with positive total vector energy. The proof compares the trace and squared Frobenius norm of the Gram matrix. Theorem 3.1 identifies equality with tightness.

The Lean theorem uses the trace estimate for a weighted sum of rank-one operators. Its grouped cutoff and strictness conclusions apply this estimate with a calibrated extra-vector weight and a weight variation.

## Verified locator

- [Author's preprint, Theorem 1.3, PDF page 2](https://www.math.auckland.ac.nz/~waldron/Preprints/Welch-bound/CLN-02-481.pdf#page=2)
- [Published article, IEEE Transactions on Information Theory 49(9), 2307–2309](https://doi.org/10.1109/TIT.2003.815788)

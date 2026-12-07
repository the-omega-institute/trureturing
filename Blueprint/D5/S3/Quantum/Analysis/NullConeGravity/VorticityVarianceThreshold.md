# Weighted strain and vorticity variances

## Abstract

The quadratic mode bracket forces a sharp tradeoff between two variance sums.

**Theorem 1.1 (The exact summability threshold).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/VorticityVarianceThreshold.variance_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/VorticityVarianceThreshold.variance_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At positive integer mode k, the two nonnegative variances have product at least one quarter of the squared bracket. The bracket has magnitude b times k squared, with b positive.

After applying the Sobolev weights, the sum of the two variances dominates b times k to the power s plus t plus two. The p-series test forces s plus t to be strictly less than minus three.

The balanced choices share a factor of b over two times k squared. The remaining powers of k have opposite exponents t minus s and s minus t. Their weighted powers coincide and the original uncertainty product is attained at every mode.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/VorticityVarianceThreshold.variance_threshold`

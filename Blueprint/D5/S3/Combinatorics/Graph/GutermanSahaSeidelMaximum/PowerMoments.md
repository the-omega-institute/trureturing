# Sharp power sums from two moments

## Abstract

A sharp real power-sum bound follows from the first two Seidel moments.

**Theorem 1.1 (The moment bound and its equality criterion).**

Lean statement: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/PowerMoments.power_sum_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/PowerMoments.power_sum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexander Guterman, Shib Sankar Saha (2026). *Extremal problems on the p-Seidel energy of graphs*. DOI: [10.48550/arXiv.2606.17828](https://doi.org/10.48550/arXiv.2606.17828). URL: <https://arxiv.org/html/2606.17828v2#S5.Thmtheorem1>.

*Commentary.*

Let n ≥ 2 be a natural number, p > 2 a real number and M = n − 1. For a nonnegative real tuple indexed by Fin n, assume that the sum of the coordinates is at least 2M and the sum of their squares is nM. Then the sum of their p-th powers is at most M to the p plus M, with equality exactly when every coordinate lies in {1,M}.

For a fixed coordinate tᵢ, summing (tⱼ−1)² over j ≠ i and using the two moments gives (tᵢ−M)(tᵢ+M−2) ≤ 0. If tᵢ > M ≥ 1, both factors are positive, so every coordinate is at most M. At order two this cap and the second moment force both coordinates to be one.

For M > 1, interpolate x to the p by a quadratic q that matches value and slope at 1 and value at M. Twice applying Rolle between 1 and M shows that the quadratic coefficient a satisfies 2a > p, so the linear coefficient p − 2a is negative.

At any other t in [0,M], subtract a multiple of (x−1)²(x−M) from the interpolation error so that the difference also vanishes at t. Repeated Rolle, using the double zero at 1, identifies six times that multiple with the strictly positive third derivative at a positive point. Thus q strictly majorizes x to the p away from the nodes. For t = 0 the first Rolle step uses continuity at zero and differentiates only at positive points.

Summing q and comparing with the tuple (M,1,…,1) leaves the linear coefficient times the excess of the first moment over 2M. Equality forces each coordinate to be a contact point. Conversely, the contact-point identity t² + M = (M+1)t and the fixed second moment then give first moment exactly 2M.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/GutermanSahaSeidelMaximum/PowerMoments.power_sum_le`

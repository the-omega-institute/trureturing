# Pair-distance penalty for opposite spectral clusters

## Abstract

Opposite spectral clusters force a quantitative penalty on pair distances.

**Theorem 1.1 (Mass at the far band edge forces a penalty on near-cluster spread).**

Lean statement: `D5/S3/Analytic/Asymptotics/SpectralClusterPenalty.spectral_cluster_penalty`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/SpectralClusterPenalty.spectral_cluster_penalty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the finite weights wᵢ be nonnegative and let the frequencies xᵢ lie in [0,1]. A near cluster lies at xᵢ≤h and a far cluster at xⱼ≥1−h with h≤1/2. Let N and F be their masses. Write Mₖ for the kth moment of d=|xᵢ−xⱼ| over ordered near-near pairs, using product weights. Let P be the weighted sum of d⁴(1−d) over all ordered pairs.

Then NP≥N(1−h)M₄+(1−2h)⁴FM₁, and N²P³≥(27/4)(1−h)(1−2h)⁸F²M₂³. The inequalities also cover zero near mass and h=1/2.

The near-near pairs cost at least (1−h)M₄. Each directed cross block costs at least (1−2h)⁴F∑ᵢwᵢxᵢ over the near indices, since d≥1−2h and 1−d≥xᵢ. Both orientations contribute. The bound d≤xᵢ+xⱼ gives M₁≤2N∑ᵢwᵢxᵢ. Moment interpolation and the cubic weighted arithmetic–geometric mean bound then give the second inequality.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/SpectralClusterPenalty.spectral_cluster_penalty`

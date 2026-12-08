# Maximum of a pair-spectrum kernel under a linear envelope

## Abstract

A linear kernel envelope gives an attained two-edge spectral maximum.

**Theorem 1.1 (Equal endpoint masses maximize the pair expectation).**

Lean statement: `D5/S3/Analytic/Asymptotics/SpectralPairEdgeMaximum.spectral_pair_edge_maximum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/SpectralPairEdgeMaximum.spectral_pair_edge_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose K(0)=0, K(1)≥0 and K(d)≤d K(1) for 0≤d≤1. Draw X and X′ independently from the same finite probability spectrum on [0,1] with mean m. Then E[K(|X−X′|)]≤2m(1−m)K(1)≤K(1)/2. The spectrum with weight 1/2 at each endpoint attains the bound. When K(1)>0, every maximizing law has precisely that distribution.

The pointwise bound |x−x′|≤x+x′−2xx′ gives E|X−X′|≤2m(1−m)≤1/2, where m=E[X]. The linear envelope transfers the estimate to the kernel. Equality forces m=1/2 and zero weighted slack. At an occupied frequency x, the diagonal pair would have positive slack 2x(1−x) if 0<x<1. With endpoint support and mean 1/2, the two endpoints carry equal mass.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/SpectralPairEdgeMaximum.spectral_pair_edge_maximum`

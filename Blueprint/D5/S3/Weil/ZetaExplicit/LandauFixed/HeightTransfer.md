# Transfer between nearby cutoff heights

## Abstract

A bound for changing the inclusive positive zero cutoff.

**Theorem 1.1 (The change in the phase sum is at most logarithmic).**

Lean statement: `D5/S3/Weil/ZetaExplicit/LandauFixed/HeightTransfer.cutoffScore_sub_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/LandauFixed/HeightTransfer.cutoffScore_sub_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 1<=V<=U<=V+2, subtract the multiplicity-weighted phase sum through V from the sum through U. Uniformly in the frequency, the norm of the difference is at most C*log(V+9).

The difference is supported exactly on V<Im(rho)<=U. The local zero count bounds the total analytic multiplicity there, and each ordinate phase has norm one.

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/LandauFixed/HeightTransfer.cutoffScore_sub_bound`
- Dependency: [D5/S3/Weil/Mertens/Cryptids/VonMangoldtCount/Foundation](../../Mertens/Cryptids/VonMangoldtCount/Foundation.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/PrimePower/SublinearOrder/RHHarmonicPairMoment](../../Mertens/IntegratedExplicit/PrimePower/SublinearOrder/RHHarmonicPairMoment.md)

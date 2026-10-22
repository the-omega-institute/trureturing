# A closed infinite-dimensional antisymmetric sector

## Abstract

The full balanced one-photon sector is antisymmetric.

**Theorem 1.1 (Every full-space system vector).**

$$\forall v \in H, p \in Nat, q \in Nat,\; \operatorname{coordinate}\left(\operatorname{balancedOutput}\left(v\right), p, q\right) = \operatorname{negate}\left(\operatorname{coordinate}\left(\operatorname{balancedOutput}\left(v\right), q, p\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonSector.balanced_one_photon_skew` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

H is lp(Function.const(Nat,Complex),2). balancedOutput(v) is beamSplitter(1/2) applied to tensor(v,lp.single 2 1 1). coordinate(w,p,q) means w(p)(q), with the environment in the outer coordinate. The domain contains every vector of the completed Hilbert space, with arbitrary support and energy.

The finite occupation expansion is antisymmetric by reversing the binomial index. The environment-one-photon embedding is lp.single in the outer coordinate and is a continuous linear map. Equality of the two coordinate functionals therefore extends from occupation vectors to the entire Hilbert space. The intersection of their closed kernels is the closed antisymmetric sector.

The sign uses the pinned rotation (t z1-r z2,r z1+t z2). Its environment-one-photon creation polynomial is antisymmetric. An environment input parity factor cannot be omitted from a full-unitary swap identity. This sector identity alone asserts no marginal half-cap or entropy minimization.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonSector.balanced_one_photon_skew`
- Dependency: [D5/S3/Quantum/QuantumChannels/FockAttenuator/BeamSplitter](BeamSplitter.md)

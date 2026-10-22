# The unrestricted infinite Fock space

## Abstract

Full Fock densities, native spectral entropy and the balanced one-photon sector.

H denotes lp(Function.const(Nat,Complex),2). DensityOperator is a bounded positive operator whose Fock diagonal has unconditional sum one. All supports, energies, ranks and entropies are unrestricted. The two-mode carrier is the nested lp space; its outer coordinate is the environment mode. Every entropy here is QuantumLogEnergy.spectralEntropy, the actual extended eigenvalue series on a full native spectral basis.

**Definition 1.1 (The same operator as a native trace-class reference).**

$$\forall rho \in DensityOperator,\; \operatorname{operator}\left(\operatorname{densityReference}\left(rho\right)\right) = \operatorname{operator}\left(rho\right)$$

*Formalization.* `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonMinimumEntropy.densityReference` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The normalized positive Fock diagonal supplies the summable diagonal of the operator absolute value. Reindexing the complete Fock basis onto its range meets the native set-indexed trace-class interface. Basis independence identifies its genuine trace. Positivity and unit trace imply contraction. Thus densityReference retains exactly the original operator.

**Theorem 1.2 (The explicit half-cap spectral implication).**

$$\forall rho \in DensityOperator,\; \operatorname{operator}\left(rho\right) \le \operatorname{complexSmul}\left(\operatorname{divide}\left(1, 2\right), identity\right) \Rightarrow \operatorname{ofReal}\left(\operatorname{log}\left(2\right)\right) \le \operatorname{spectralEntropy}\left(\operatorname{densityReference}\left(rho\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonMinimumEntropy.density_entropy_lower_of_half_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If this same density operator is bounded by one half of the identity, its actual spectral entropy is at least log(2). This conditional statement uses the scalar-cap inequality with c=1/2. It does not assert the operator bound for an attenuator output or establish attainment.

## References

- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonMinimumEntropy.densityReference`
- Truth anchor: `D5/S3/Quantum/QuantumChannels/FockAttenuator/BalancedOnePhotonMinimumEntropy.density_entropy_lower_of_half_bound`
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/SpectralEntropyCap](../../Analysis/TraceClass/SpectralEntropyCap.md)
- Dependency: [D5/S3/Quantum/QuantumChannels/FockAttenuator/Attenuator](Attenuator.md)

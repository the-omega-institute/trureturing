# CHSH Endpoint Multiplicities

## Abstract

The two local anticommutator kernels determine the multiplicities of the signed CHSH endpoints.

Let each party have a pair of Hermitian involutions on a finite complex matrix index type with decidable equality. The two index types may be different or empty. Write S for the CHSH matrix and m(s) for the complex dimension of its eigenspace at s. The letters a and b denote the complex kernel dimensions of the two local anticommutators.

Both conditions on the local observables matter. Replacing one observable by zero, leaving Z as its partner and using the Pauli pair Z and X at the other site, gives both local nullities two but CHSH square equal to twice the identity. For Hermiticity, take A₀ = B₀ = Z, A₁ = (3iZ + 5X)/4 and B₁ = (3Z + 4X)/5. All four square to the identity. Both anticommutators are invertible, while the local commutators multiplied by i have spectra ±5/2 and ±8/5, so their tensor product has eigenvalue four. The sign exchange gives both CHSH endpoints in that sector. Swapping the settings or the parties gives examples for the other assumptions. These examples follow by exact algebra.

**Theorem 1.1 (The signed CHSH endpoints have multiplicity determined by the two local kernels).**

$$2 \mid a \land 2 \mid b \land 4m(2\sqrt{2})=ab \land 4m(-2\sqrt{2})=ab$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/CHSHEndpointMultiplicity.endpointMultiplicity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* J. Kiukas; R. F. Werner (2010). *Maximal violation of Bell inequalities by position measurements*. DOI: [10.1063/1.3447736](https://doi.org/10.1063/1.3447736). URL: <https://arxiv.org/abs/0912.3740v1>.

*Commentary.*

The local anticommutator and the Hermitian multiple of the commutator have squared sum four times the identity. The kernel of the anticommutator is exhausted by the two extremal commutator sectors. Conjugation by the first local involution exchanges those sectors. The two same-sign products give exactly the area-four eigenspace. The CHSH balance law then gives both multiplicities.

## References

- Truth anchor: `D5/S3/QuantumBounds/CHSHEndpointMultiplicity.endpointMultiplicity`
- Dependency: [D5/S3/QuantumBounds/CHSHSectorMultiplicity](CHSHSectorMultiplicity.md)

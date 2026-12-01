# Ge–Li–Tang–Zhou Question 4.1

## Abstract

Ge–Li–Tang–Zhou Question 4.1

Question 4.1 displays a normalized scalar DDVV quotient. These theorems evaluate its expectation under independent samples with a common positive Gaussian scale. The matrix-valued commutator and the unnormalized squared commutator sum are separate observables.

**Definition 1.1 (Gaussian coordinate law).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVV.gaussianCoordinates`

*Formalization.* `D5/S3/Geometry/DDVV/GaussianDDVV.gaussianCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For any finite index type I, gaussianCoordinates I is Mathlib stdGaussian on EuclideanSpace real I with its canonical real inner product. The standard orthonormal coordinate basis gives the pushforward of a product of independent centered real Gaussians with variance one.

**Definition 1.2 (The DDVV quotient).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVV.ddvv`

*Formalization.* `D5/S3/Geometry/DDVV/GaussianDDVV.ddvv` (`✓ std3`).

*Citation.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For a finite sample family B of square matrices, ddvv B is the sum over ordered pairs r,s of the squared raw Frobenius norm of B(r)B(s) − B(s)B(r), divided by the square of the sum over r of squared raw Frobenius norms of B(r). Lean’s total real division assigns zero to the all-zero sample.

**Definition 1.3 (Actual Hermitian Gaussian coordinate assembly).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVV.sample`

*Formalization.* `D5/S3/Geometry/DDVV/GaussianDDVV.sample` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For finite matrix index A, scalar index K and sample index R, sample q z r is the sum of z(r,a) times matrixUnit q a over the full UnitIndex A K. Standard Gaussian z on R × UnitIndex gives jointly independent real coordinates. With the full orthonormal basis of the self-adjoint space, replacing z with sigma times z gives independent Frobenius-isotropic Gaussian matrices with variance sigma squared per orthonormal coordinate.

**Definition 1.4 (Real scalar basis).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVV.realBasis`

*Formalization.* `D5/S3/Geometry/DDVV/GaussianDDVV.realBasis` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

The real orthonormal coordinate basis indexed by Fin 1 maps its unique index to one.

**Definition 1.5 (Complex scalar basis).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVV.complexBasis`

*Formalization.* `D5/S3/Geometry/DDVV/GaussianDDVV.complexBasis` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

The complex scalar basis indexed by Fin 2 uses Mathlib’s ordered orthonormal basis (1,i).

**Definition 1.6 (Quaternion scalar basis).**

Lean statement: `D5/S3/Geometry/DDVV/GaussianDDVV.quaternionBasis`

*Formalization.* `D5/S3/Geometry/DDVV/GaussianDDVV.quaternionBasis` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

The quaternion scalar basis indexed by Fin 4 is induced by the Mathlib real isometry taking a quaternion to its four components in order (1,i,j,k).

**Theorem 1.7 (GOE expectation).**

$$\forall n \in \mathrm{Nat},\; \forall m \in \mathrm{Nat},\; \left(0 < n \land 0 < m\right) \Rightarrow \left(\forall sigma \in \mathbb{R},\; 0 < sigma \Rightarrow \operatorname{integral}\left(\operatorname{gaussianCoordinates}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(m\right), \operatorname{UnitIndex}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(1\right)\right)\right)\right), (z: \operatorname{EuclideanSpace}\left(\mathbb{R}, \operatorname{Prod}\left(\operatorname{Fin}\left(m\right), \operatorname{UnitIndex}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(1\right)\right)\right)\right) \mapsto \operatorname{ddvv}\left(\operatorname{sample}\left(realBasis, \operatorname{smul}\left(sigma, z\right)\right)\right))\right) = \frac{(\operatorname{cast}\left(1\right): \mathbb{R}) \cdot (\operatorname{cast}\left(n\right): \mathbb{R}) \cdot \left((\operatorname{cast}\left(m\right): \mathbb{R}) - 1\right) \cdot \left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(1\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R}) - 1\right)}{\left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(1\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R})\right) \cdot \left((\operatorname{cast}\left(m\right): \mathbb{R}) \cdot \left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(1\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R})\right) + 2\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/GaussianDDVV.goe_expectation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For positive matrix order n and sample count m and real sigma > 0, the expected ddvv quotient of sample realBasis (sigma times z) under gaussianCoordinates is n(m−1)(d−1)/[d(md+2)] with d=n+choose(n,2).

**Theorem 1.8 (GUE expectation).**

$$\forall n \in \mathrm{Nat},\; \forall m \in \mathrm{Nat},\; \left(0 < n \land 0 < m\right) \Rightarrow \left(\forall sigma \in \mathbb{R},\; 0 < sigma \Rightarrow \operatorname{integral}\left(\operatorname{gaussianCoordinates}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(m\right), \operatorname{UnitIndex}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(2\right)\right)\right)\right), (z: \operatorname{EuclideanSpace}\left(\mathbb{R}, \operatorname{Prod}\left(\operatorname{Fin}\left(m\right), \operatorname{UnitIndex}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(2\right)\right)\right)\right) \mapsto \operatorname{ddvv}\left(\operatorname{sample}\left(complexBasis, \operatorname{smul}\left(sigma, z\right)\right)\right))\right) = \frac{(\operatorname{cast}\left(2\right): \mathbb{R}) \cdot (\operatorname{cast}\left(n\right): \mathbb{R}) \cdot \left((\operatorname{cast}\left(m\right): \mathbb{R}) - 1\right) \cdot \left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(2\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R}) - 1\right)}{\left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(2\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R})\right) \cdot \left((\operatorname{cast}\left(m\right): \mathbb{R}) \cdot \left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(2\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R})\right) + 2\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/GaussianDDVV.gue_expectation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For positive n and m and real sigma > 0, the expected ddvv quotient of sample complexBasis (sigma times z) under gaussianCoordinates is 2n(m−1)(d−1)/[d(md+2)] with d=n+2 choose(n,2).

**Theorem 1.9 (Raw quaternionic GSE expectation).**

$$\forall n \in \mathrm{Nat},\; \forall m \in \mathrm{Nat},\; \left(0 < n \land 0 < m\right) \Rightarrow \left(\forall sigma \in \mathbb{R},\; 0 < sigma \Rightarrow \operatorname{integral}\left(\operatorname{gaussianCoordinates}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(m\right), \operatorname{UnitIndex}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(4\right)\right)\right)\right), (z: \operatorname{EuclideanSpace}\left(\mathbb{R}, \operatorname{Prod}\left(\operatorname{Fin}\left(m\right), \operatorname{UnitIndex}\left(\operatorname{Fin}\left(n\right), \operatorname{Fin}\left(4\right)\right)\right)\right) \mapsto \operatorname{ddvv}\left(\operatorname{sample}\left(quaternionBasis, \operatorname{smul}\left(sigma, z\right)\right)\right))\right) = \frac{(\operatorname{cast}\left(4\right): \mathbb{R}) \cdot (\operatorname{cast}\left(n\right): \mathbb{R}) \cdot \left((\operatorname{cast}\left(m\right): \mathbb{R}) - 1\right) \cdot \left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(4\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R}) - 1\right)}{\left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(4\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R})\right) \cdot \left((\operatorname{cast}\left(m\right): \mathbb{R}) \cdot \left((\operatorname{cast}\left(n\right): \mathbb{R}) + (\operatorname{cast}\left(4\right): \mathbb{R}) \cdot (\operatorname{cast}\left(\operatorname{choose}\left(n, 2\right)\right): \mathbb{R})\right) + 2\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/DDVV/GaussianDDVV.gse_expectation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jianquan Ge; Fagui Li; Zizhou Tang; Yi Zhou (2024). *A survey on the DDVV-type inequalities*. DOI: [10.11845/sxjz.2024001a](https://doi.org/10.11845/sxjz.2024001a). URL: <https://arxiv.org/abs/2402.01085v1>.

*Commentary.*

For positive n and m and real sigma > 0, the expected ddvv quotient of sample quaternionBasis (sigma times z) under gaussianCoordinates is 4n(m−1)(d−1)/[d(md+2)] with d=n+4 choose(n,2). The raw integer-coordinate quaternion multiplication table supplies the same-edge identity for distinct scalar basis units. All three results include n=1 and m=1, which give zero.

## References

- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.complexBasis`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.ddvv`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.gaussianCoordinates`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.goe_expectation`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.gse_expectation`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.gue_expectation`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.quaternionBasis`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.realBasis`
- Truth anchor: `D5/S3/Geometry/DDVV/GaussianDDVV.sample`
- Dependency: [D5/S3/Geometry/DDVV/HermitianCommutatorCount](HermitianCommutatorCount.md)
- Dependency: [D5/S3/Topology/Measures/GaussianAlternatingQuotient](../../Topology/Measures/GaussianAlternatingQuotient.md)

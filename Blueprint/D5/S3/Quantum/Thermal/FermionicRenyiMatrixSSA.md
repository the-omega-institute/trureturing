# Fermionic matrix Renyi strong subadditivity

## Abstract

Strong subadditivity of the binary spectral Renyi entropy for every finite Hermitian contraction at orders strictly between zero and one.

The matrix theorem applies to arbitrary dimensions and pairwise disjoint principal index sets. It requires no simultaneous diagonalization of different restrictions. The scalar entropy convention is that of Camilo, Landi and Eliëns, Section IV.2. Identifying the resulting spectral functional with the density-operator entropy of a Gaussian CAR state is a further correspondence; the theorem here concerns the full matrix step. Orders zero and one are excluded.

**Definition 1.1 (Hermitian contractions).**

$$\forall (\iota: \operatorname{Type}), ([\operatorname{DecidableEq}\left(\iota\right)] \forall (H: \operatorname{Matrix}\left(\iota, \iota, \mathbb{C}\right)), (\operatorname{IsContraction}\left(H\right) = \left((\operatorname{Matrix.IsHermitian}\left(H\right)) \land ((\operatorname{Matrix.PosSemidef}\left((1) + (H)\right)) \land (\operatorname{Matrix.PosSemidef}\left((1) - (H)\right)))\right)))$$

*Formalization.* `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.IsContraction` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

The two positive semidefinite endpoint matrices express the order interval −I≤H≤I. The Hermitian eigenvector equations give −1≤λ≤1. Injective principal restriction preserves both endpoint matrices and Hermiticity. Equality at either endpoint is permitted.

**Definition 1.2 (The binary spectral entropy).**

$$\forall (\iota: \operatorname{Type}), ([\operatorname{Fintype}\left(\iota\right)] [\operatorname{DecidableEq}\left(\iota\right)] \forall (\alpha: \mathbb{R}), (\forall (H: \operatorname{Matrix}\left(\iota, \iota, \mathbb{C}\right)), (\operatorname{spectralEntropy}\left(\alpha, H\right) = \operatorname{dite}\left(\operatorname{Matrix.IsHermitian}\left(H\right), \lambda (h: \operatorname{Matrix.IsHermitian}\left(H\right)) \mapsto ((\frac{1}{2}) \cdot (\sum_{(i: \iota)} (\operatorname{D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel.renyiFunction}\left(\alpha, \operatorname{Matrix.IsHermitian.eigenvalues}\left(h, i\right)\right)))), \operatorname{Function.const}\left(\neg (\operatorname{Matrix.IsHermitian}\left(H\right)), (0: \mathbb{R})\right)\right))))$$

*Formalization.* `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.spectralEntropy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

The functional is half the sum of the binary mode function over the entire spectrum, and is zero for a non-Hermitian input. For a spectrum paired as ±λ, evenness of the scalar function makes this one binary entropy per pair. The matrix proof does not assume this pairing or assert a physical realization.

**Definition 1.3 (Two logarithmic determinant pencils).**

$$\forall (\iota: \operatorname{Type}), ([\operatorname{Fintype}\left(\iota\right)] [\operatorname{DecidableEq}\left(\iota\right)] \forall (H: \operatorname{Matrix}\left(\iota, \iota, \mathbb{C}\right)), (\forall (x: \mathbb{R}), (\operatorname{logPencil}\left(H, x\right) = (\operatorname{Real.log}\left(\operatorname{Complex.re}\left(\operatorname{Matrix.det}\left((1) + ((x: \mathbb{R}) \cdot H)\right)\right)\right)) + (\operatorname{Real.log}\left(\operatorname{Complex.re}\left(\operatorname{Matrix.det}\left((1) - ((x: \mathbb{R}) \cdot H)\right)\right)\right)))))$$

*Formalization.* `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.logPencil` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

For 0≤x<1 the matrices I+xH and I−xH are positive definite: each is a convex combination of the positive identity and one positive semidefinite endpoint. Subentropy.DensityKernel.det_spectral gives their determinants as the products of 1+xλ and 1−xλ. Positivity permits the real logarithms to combine into the sum of log(1−λ²x²).

**Theorem 1.4 (An integrable positive determinant mixture).**

$$\forall (\iota: \operatorname{Type}), ([\operatorname{Fintype}\left(\iota\right)] [\operatorname{DecidableEq}\left(\iota\right)] \forall (H: \operatorname{Matrix}\left(\iota, \iota, \mathbb{C}\right)), ((\operatorname{IsContraction}\left(H\right)) \Rightarrow (\forall (\alpha: \mathbb{R}), ((0 < \alpha) \Rightarrow ((\alpha < 1) \Rightarrow ((\operatorname{MeasureTheory.IntegrableOn}\left(\lambda (x: \mathbb{R}) \mapsto ((\operatorname{D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel.renyiWeight}\left(\alpha, x\right)) \cdot (\operatorname{logPencil}\left(H, x\right))), \operatorname{Set.Ioo}\left((0: \mathbb{R}), 1\right), \operatorname{MeasureTheory.volume}\right)) \land (\operatorname{spectralEntropy}\left(\alpha, H\right) = ((\frac{\operatorname{Fintype.card}\left(\iota\right)}{2}) \cdot (\operatorname{Real.log}\left(2\right))) + ((\frac{1}{2}) \cdot (\int_{(x: \mathbb{R}) \in \operatorname{Set.Ioo}\left((0: \mathbb{R}), 1\right)} ((\operatorname{D5.S3.Quantum.Analysis.FermionicRenyiStieltjes.PositiveKernel.renyiWeight}\left(\alpha, x\right)) \cdot (\operatorname{logPencil}\left(H, x\right)))\,dx)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.entropy_mixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

Apply PositiveKernel.stieltjes_representation to each eigenvalue and interchange the finite sum and the integral. The scalar integrability theorem includes λ=±1, so the logarithmic singularity at the excluded endpoint x=1 is integrable. The factor one half normalizes the entire spectrum, and the constant is half the dimension times log 2.

**Theorem 1.5 (Strong subadditivity on principal index sets).**

$$\forall (\iota: \operatorname{Type}), ([\operatorname{DecidableEq}\left(\iota\right)] \forall (H: \operatorname{Matrix}\left(\iota, \iota, \mathbb{C}\right)), ((\operatorname{IsContraction}\left(H\right)) \Rightarrow (\forall (A: \operatorname{Finset}\left(\iota\right)), (\forall (B: \operatorname{Finset}\left(\iota\right)), (\forall (C: \operatorname{Finset}\left(\iota\right)), ((\operatorname{Disjoint}\left(A, B\right)) \Rightarrow ((\operatorname{Disjoint}\left(A, C\right)) \Rightarrow ((\operatorname{Disjoint}\left(B, C\right)) \Rightarrow (\forall (\alpha: \mathbb{R}), ((0 < \alpha) \Rightarrow ((\alpha < 1) \Rightarrow ((\operatorname{spectralEntropy}\left(\alpha, \operatorname{Matrix.submatrix}\left(H, (\operatorname{Subtype.val}: (\operatorname{Subtype}\left(\lambda (i: \iota) \mapsto (i \in ((A) \cup (B)) \cup (C))\right)) \Rightarrow \iota), (\operatorname{Subtype.val}: (\operatorname{Subtype}\left(\lambda (i: \iota) \mapsto (i \in ((A) \cup (B)) \cup (C))\right)) \Rightarrow \iota)\right)\right)) + (\operatorname{spectralEntropy}\left(\alpha, \operatorname{Matrix.submatrix}\left(H, (\operatorname{Subtype.val}: (\operatorname{Subtype}\left(\lambda (i: \iota) \mapsto (i \in B)\right)) \Rightarrow \iota), (\operatorname{Subtype.val}: (\operatorname{Subtype}\left(\lambda (i: \iota) \mapsto (i \in B)\right)) \Rightarrow \iota)\right)\right)) \le (\operatorname{spectralEntropy}\left(\alpha, \operatorname{Matrix.submatrix}\left(H, (\operatorname{Subtype.val}: (\operatorname{Subtype}\left(\lambda (i: \iota) \mapsto (i \in (A) \cup (B))\right)) \Rightarrow \iota), (\operatorname{Subtype.val}: (\operatorname{Subtype}\left(\lambda (i: \iota) \mapsto (i \in (A) \cup (B))\right)) \Rightarrow \iota)\right)\right)) + (\operatorname{spectralEntropy}\left(\alpha, \operatorname{Matrix.submatrix}\left(H, (\operatorname{Subtype.val}: (\operatorname{Subtype}\left(\lambda (i: \iota) \mapsto (i \in (B) \cup (C))\right)) \Rightarrow \iota), (\operatorname{Subtype.val}: (\operatorname{Subtype}\left(\lambda (i: \iota) \mapsto (i \in (B) \cup (C))\right)) \Rightarrow \iota)\right)\right))))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.strong_subadditivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Giancarlo Camilo, Gabriel T. Landi, Sebas Eliëns (2019). *Strong subadditivity of the Rényi entropies for bosonic and fermionic Gaussian states*. DOI: [10.1103/PhysRevB.99.045155](https://doi.org/10.1103/PhysRevB.99.045155). URL: <https://arxiv.org/abs/1810.07070v2>.

*Commentary.*

Apply GaussianRenyiStrongSubadditivity.log_koteljanskii directly to each of the two common global positive definite pencils. Their principal blocks are exactly the pencils of the principal restrictions of H. Add the two inequalities, multiply by the positive scalar density, and integrate. The integrals are finite by the mixture theorem, including pure modes. Disjointness makes the dimension constants cancel. The empty principal determinant is one and the empty entropy sum is zero, so empty sets need no exception.

## References

- Truth anchor: `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.IsContraction`
- Truth anchor: `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.entropy_mixture`
- Truth anchor: `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.logPencil`
- Truth anchor: `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.spectralEntropy`
- Truth anchor: `D5/S3/Quantum/Thermal/FermionicRenyiMatrixSSA.strong_subadditivity`
- Dependency: [D5/S3/Quantum/Analysis/FermionicRenyiStieltjes/PositiveKernel](../Analysis/FermionicRenyiStieltjes/PositiveKernel.md)
- Dependency: [D5/S3/Quantum/Subentropy/DensityKernel](../Subentropy/DensityKernel.md)
- Dependency: [D5/S3/Quantum/Thermal/GaussianRenyiStrongSubadditivity](GaussianRenyiStrongSubadditivity.md)

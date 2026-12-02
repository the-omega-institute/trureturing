# MUB Hadamard Compatibility

## Abstract

Exact Hadamard atlases retain relative gauges when testing four-MUB compatibility.

**Definition 1.1 (Complex square matrices).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.ComplexSquare`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.ComplexSquare` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A square matrix over the complex numbers on a coordinate type n.

**Definition 1.2 (Unit squared entry norms).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.EntrywiseUnit`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.EntrywiseUnit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every entry of a rectangular complex matrix has squared norm one.

**Definition 1.3 (Unnormalized complex Hadamard matrices).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsComplexHadamard`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsComplexHadamard` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On a finite coordinate type with decidable equality, every entry has squared norm one and H times its adjoint equals the cardinality times the identity.

**Definition 1.4 (Row and column monomial equivalence).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HadamardEquivalent`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HadamardEquivalent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two complex square matrices are related by row and column permutations and multiplication by row and column phases of squared norm one.

**Theorem 1.5 (Reflexivity of Hadamard equivalence).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_refl`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_refl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every complex square matrix is Hadamard equivalent to itself.

**Theorem 1.6 (Transitivity of Hadamard equivalence).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_trans`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_trans` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equivalence of H to K and of K to L implies equivalence of H to L.

**Theorem 1.7 (Symmetry of Hadamard equivalence).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If H is Hadamard equivalent to K, then K is Hadamard equivalent to H.

**Definition 1.8 (Flat transitions between matrices).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HadamardUnbiased`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HadamardUnbiased` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every entry of the adjoint of H times K has squared norm equal to the finite coordinate cardinality.

**Theorem 1.9 (Symmetry of flat transitions).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardUnbiased_symm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardUnbiased_symm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If H and K have a flat transition in this sense, then K and H do as well.

**Definition 1.10 (Six-coordinate carrier).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.I6`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.I6` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coordinate type is the disjoint sum of two copies of Fin 3.

**Definition 1.11 (Order-six complex matrices).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.Mat6`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.Mat6` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A complex square matrix on the six-coordinate carrier I6.

**Definition 1.12 (Three pairwise unbiased Hadamard matrices).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.FourMUBHadamardWitness`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.FourMUBHadamardWitness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A witness supplies three order-six complex Hadamard matrices, with a flat transition for every distinct pair.

**Definition 1.13 (Exact atlas contract).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsExactHadamardAtlas`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsExactHadamardAtlas` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every order-six matrix H, H is complex Hadamard exactly when some atlas entry is Hadamard equivalent to H.

**Definition 1.14 (Compatibility of lifted atlas entries).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HasLiftedFourMUBWitness`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HasLiftedFourMUBWitness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Three matrices each have a Hadamard-equivalent representative in the atlas and have flat transitions for every distinct pair. Compatibility is tested on the lifted matrices.

**Theorem 1.15 (Exact atlas reduction).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.nonempty_fourMUBHadamardWitness_iff_lifted_atlas`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.nonempty_fourMUBHadamardWitness_iff_lifted_atlas` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an exact atlas, a FourMUBHadamardWitness exists if and only if a lifted four-MUB witness exists over that atlas.

**Theorem 1.16 (Exclusion through an exact atlas).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.no_fourMUBHadamardWitness_of_no_lifted_atlas`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.no_fourMUBHadamardWitness_of_no_lifted_atlas` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If an exact atlas has no lifted four-MUB witness, then no FourMUBHadamardWitness exists.

**Theorem 1.17 (Independent equivalence can change compatibility).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.independent_hadamard_equivalence_does_not_preserve_unbiasedness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.independent_hadamard_equivalence_does_not_preserve_unbiasedness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There exist order-two complex Hadamard matrices H, K and L such that K and L are Hadamard equivalent, H and L are unbiased, and H and K are not unbiased. The witnesses are the order-two Fourier matrix and its row-phased partner.

**Definition 1.18 (Four mutually unbiased projector contexts).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsFourMUBContextFamily`

*Formalization.* `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsFourMUBContextFamily` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four rank-one contexts in dimension six have projector overlap one-sixth for every pair of outcomes from distinct contexts.

**Theorem 1.19 (Maximal context incompatibility).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_maximal_incompatibility`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_maximal_incompatibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every distinct pair in a four-MUB context family has normalized incompatibility equal to one.

**Theorem 1.20 (Orthogonal centered context planes).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_pairwise_orthogonal_planes`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_pairwise_orthogonal_planes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every context in a four-MUB family is a record measurement, then distinct contexts have orthogonal centered projector planes.

**Theorem 1.21 (Aggregate commutator square).**

Lean statement: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_commutator_sum_ten`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_commutator_sum_ten` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For distinct contexts in a dimension-six four-MUB family, the sum over all pairs of outcomes of the Hilbert-Schmidt square of their projector commutator equals ten.

## Block unbiased ranks for binary POVMs and qubits

Shaari, Nasir and Mancini ask which rank profiles admit block mutually unbiased pairs. For nonzero finite effects Mᵢ=AᵢAᵢ* and Nⱼ=BⱼBⱼ* use injective factors and ranks rᵢ,sⱼ. Their condition is that Aᵢ*NⱼAᵢ=τEᵢⱼ with τ=γ²>0 common and Eᵢⱼ an orthogonal projection of rank min(rᵢ,sⱼ). Summing the traces of all blocks gives D=τΣᵢⱼ min(rᵢ,sⱼ), since ΣᵢMᵢ=ΣⱼNⱼ=I. These are the exact rank conditions in `D5/L/Divergence/shaarinasirmancini2026block`.

For two binary POVMs in dimension D, summing the two projection compressions gives Aᵢ*Aᵢ≤2τI. Hence every effect in either POVM is at most 2τI. If all four effects have full rank, every compression projection is identity. This forces each effect to equal I/2 and τ=1/4. Otherwise exchange and relabel so M₀ has the globally smallest rank r<D. Its two compressions are identity on its support, so M₀=2τP for a rank-r projection P. Positivity of I−M₀ gives 2τ≤1. The same complement has eigenvalue one, so its upper bound gives 2τ≥1. Thus the first measurement is projective and τ=1/2.

For either projection effect, the two conditional compression projections sum to two times identity and therefore both are identity. Thus the opposite effects have diagonal blocks I_r/2 and I_(D−r)/2 and off-diagonal blocks C and −C. Their eigenvalues are pairs 1/2±σ_l for the singular values σ_l of C and |D−2r| extra values 1/2. They are positive semidefinite exactly for ‖C‖≤1/2. If k singular values equal 1/2, their ranks are both D−k with 0≤k≤min(r,D−r). Conversely any such C gives the required maximal-rank blocks. A rectangular partial isometry of rank k scaled by 1/2 realizes every allowed profile.

For dimension two with arbitrary positive ranks, suppose one measurement has all m effects full rank. Then every effect of rank s in the other measurement must equal mτ times a rank-s projection, by summing its m full compression projections. These projections sum to a scalar matrix. Each rank-two projection is identity, and the rank-one Bloch vectors must sum to zero. This happens exactly when the rank-one count is zero or at least two. A regular polygon or an antipodal pair realizes the required vectors. Take the full-rank measurement uniform at I/m and scale the projections in the other measurement by the reciprocal of their scalar sum.

If both qubit measurements contain both ranks, write m,n for the total counts and u,v for their positive full-rank counts. Every full-rank block satisfies MᵢNⱼ=τI. Thus within each side all full effects coincide, say M and N=τM⁻¹. Each rank-one effect is a projection times nτ or mτ respectively. The averages of those projections are positive trace-one multiples of I−uM and I−vN. Their Bloch vectors are oppositely directed, or zero, because M and its positive reciprocal have opposite traceless directions. Hence their trace overlap is at most 1/2. Yet each rank-one pair has overlap 1/(mnτ)=(mn+uv)/(2mn)>1/2 by the trace identity, which excludes these profiles.

The remaining qubit case has one entire rank-one measurement, with m≥2 outcomes, and the other has b rank-one and v full-rank effects. Here τ=2/(mn) for n=b+v. Summing the first normalized rank-one projections gives mI/2. Each opposite effect has expectation 1/n on every such projection and hence trace 2/n. Its Bloch vector in the form (I+q·σ)/n is orthogonal to the span of the first vectors, has length one for rank one and length strictly less than one for rank two. The two vector families each sum to zero. Conversely these conditions give every block its required rank and squared singular value τ.

If m is even, choose its vectors in antipodal pairs on a line. The opposite measurement can place b unit vectors in the perpendicular plane with sum zero whenever b=0 or b≥2. For b=1, at least two full-rank vectors are necessary by the triangle inequality and suffice by equal cancellation of the single unit vector. If m is odd, its zero-sum unit vectors span at least a plane, leaving at most a line. Unit vectors on that line have an integer signed sum. For odd b the modulus is at least one, so v≥2 is necessary. For even b, antipodal pairs suffice. For odd b and v≥2, use an imbalance of exactly one and cancel it by v equal vectors of length 1/v. A regular polygon for the first measurement realizes all these choices in dimension two.

## References

- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.ComplexSquare`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.EntrywiseUnit`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.FourMUBHadamardWitness`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HadamardEquivalent`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HadamardUnbiased`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.HasLiftedFourMUBWitness`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.I6`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsComplexHadamard`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsExactHadamardAtlas`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.IsFourMUBContextFamily`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.Mat6`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_commutator_sum_ten`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_maximal_incompatibility`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.fourMUBContexts_have_pairwise_orthogonal_planes`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_refl`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_symm`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardEquivalent_trans`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.hadamardUnbiased_symm`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.independent_hadamard_equivalence_does_not_preserve_unbiasedness`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.no_fourMUBHadamardWitness_of_no_lifted_atlas`
- Truth anchor: `D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility.nonempty_fourMUBHadamardWitness_iff_lifted_atlas`
- Dependency: [D5/S3/Quantum/Tomography/MutuallyUnbiasedDiagonalPlanes](../MutuallyUnbiasedDiagonalPlanes.md)

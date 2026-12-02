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

## Block unbiased ranks with one binary qutrit measurement

Let τ be the common squared singular value and S=Σᵢⱼ min(rᵢ,sⱼ). The same projection-compression argument gives τ=d/S, tr Mᵢ=τΣⱼ min(rᵢ,sⱼ), and tr Nⱼ=τΣᵢ min(rᵢ,sⱼ). The following conditions use positive ranks and allow repeated effects at distinct outcome labels.

In any dimension, if both measurements have a full-rank effect, one measurement must consist entirely of full-rank effects. For full-rank M and N the block condition gives N=τM⁻¹. Summing the traces of all blocks involving N gives tr N=τΣᵢ rᵢ, and the analogous sum gives tr M=τΣⱼ sⱼ. Cauchy–Schwarz for the eigenvalues of M and their reciprocals yields (Σᵢ rᵢ)(Σⱼ sⱼ)≥d²/τ. However, rᵢsⱼ≤d min(rᵢ,sⱼ) for every pair, strictly when both ranks are proper. If both measurements have a proper-rank effect, summation gives a strict upper bound dS=d²/τ, a contradiction.

If all m effects on the first side have rank d, summing Bⱼ*MᵢBⱼ=τI over i gives Nⱼ=mτPⱼ with Pⱼ a projection of rank sⱼ. Thus the opposing ranks are feasible exactly when projections Pⱼ of those ranks sum to (Σⱼ sⱼ)/d times identity. Given these projections, take Mᵢ=I/m and Nⱼ=dPⱼ/(Σⱼ sⱼ). The smaller Gram matrix of every overlap is τI with τ=d/(mΣⱼ sⱼ).

Suppose the binary effects E and F=I−E have ranks a<b and some opposing rank is at least b. The common spectral subspace R where 0<E<I has dimension w=a+b−d. The two support compressions of that opposing effect are τ times the inverses of E and F on their respective supports. On R this forces E=F=I/2. Write T(s)=min(a,s)/a−min(b,s)/b, which is nonnegative and is zero exactly for s≥b. The row trace identities give (a−w/2)/a−(b−w/2)/b=τΣⱼ T(sⱼ)≥0. Since a<b, this forces w=0 and every sⱼ≥b. If E and F were assumed projective, the same trace comparison applies directly with w=0.

For complementary projections of unequal ranks, τ=1/n for n opposing effects. These effects have diagonal blocks I_a/n and I_b/n and normalized off-diagonal blocks Cⱼ with Σⱼ Cⱼ=0. A singular-value decomposition gives positivity exactly for contractions Cⱼ, and rank d−kⱼ where kⱼ is the number of unit singular values. For n=1 the opposing rank must be d. For n=2 the ranks must agree, realized with opposite contractions. For n≥3 every tuple in [b,d]ⁿ occurs. Use rectangular diagonal Cⱼ with exactly the first kⱼ coordinates on the unit circle. In each coordinate with two or more unit entries, use roots of unity there and zero elsewhere. If exactly one entry must be a unit, use 1 and distribute −1/(n−1) over the other entries. Where no unit is required, use zeros. This fixes the ranks and makes the sum zero.

In complex dimension three, let x,y,z count ranks 1,2,3 on the opposing side, n=x+y+z≥1, and ℓ=y+z. The feasible profiles for each unordered binary rank pair are as follows. For (1,1) and (1,3) none occur. For (1,2), require x=0 and either n≥3 or y≠1. For (2,2), require (x,y,z)=(1,1,0), or x=2 and ℓ=2, or x≥3 and ℓ≤x. For (2,3), require x≥3 and y=z=0. For (3,3), require x=y or max(x,y)≥3.

The pair (1,1) cannot sum to identity, and (1,2) is projective, so the preceding criteria settle both cases. For (1,3) an opposing full-rank effect is impossible by the unequal-rank result. If all sⱼ≤2, then tr E=nτ=3n/(n+Σⱼ sⱼ)≥1 for the rank-one effect E. Since E≤I, this forces an eigenvalue one, contradicting the full rank of I−E.

For (2,3) an opposing full-rank effect is again excluded. For sⱼ≤2 both Gram matrices on the domain of Bⱼ equal τI, so Nⱼ=2τPⱼ and Pⱼ(E−I/2)Pⱼ=0. The trace identity gives tr E=3/2. Its two positive eigenvalues are strictly below one because F has full rank, so both exceed 1/2. A two-dimensional subspace must meet their positive spectral subspace and cannot have zero compression of E−I/2. Thus every sⱼ=1 and x≥3. Conversely, take E=diag(3/4,3/4,0) and Nⱼ=(3/x)vⱼvⱼ* for vⱼ=(1,ωʲ,ω²ʲ)/√3 and ω a primitive x-th root. Fourier sums give normalization and every vⱼ has E-expectation 1/2.

For (3,3), use the scalar sum of projections. Express rank-two projections as I minus rank-one projections. The required equality becomes Σᵢ₌₁ˣ Pᵢ−Σⱼ₌₁ʸ Qⱼ=((x−y)/3)I with all these projections rank one. For x=y, pair identical projections. For x>y, the positive sum of the Pᵢ must have rank three, so x≥3. Conversely, put all Qⱼ on the first coordinate, set δ=(x−y)/3, and take the Pᵢ on the unit vectors (√(y+δ),√δ ωⁱ,√δ ω²ⁱ)/√x for ω a primitive x-th root. Their projections sum to diag(y+δ,δ,δ). The case y>x follows by exchanging P and Q.

For (2,2), E and F each have one zero eigenvalue, so there is one eigenvalue one of E. The trace identity gives tr E=3/2. In a common eigenbasis E=diag(1,0,1/2), and τ=3/[2(x+2ℓ)]. If an opposing effect has rank at most two it is 2τP, with P(E−I/2)P=0 as above. A rank-two range contains the third coordinate line because its image in the first two coordinates is totally isotropic for diag(1,−1), hence has dimension at most one. Its unit line there has equal moduli on the two coordinates. Thus every rank-two effect has diagonal τ(1,1,2), with only the (1,2) off-diagonal entry τη and its conjugate, where |η|=1. For rank three, the two support compressions force the same form with |η|<1. Conversely these forms give τ times the binary support projections as the two ambient Gram matrices.

Write a rank-one effect as 2τvv* with v=(a,aω̄,√p ζ̄), a=√((1−p)/2), 0≤p≤1 and |ω|=|ζ|=1. These are exactly the allowed rank-one effects, up to the irrelevant overall phase. Normalization is equivalent to Σpⱼ=(x−ℓ)/3, Σ(1−pⱼ)ωⱼ+Σηⱼ=0, Σaⱼ√pⱼ ζⱼ=0 and Σaⱼ√pⱼ ζⱼω̄ⱼ=0. The first identity matches the third diagonal and then the other diagonals follow from τ. In particular ℓ≤x.

The case x=0 contradicts n≥1. For x≤2 and ℓ=0, the total rank is too small. If x=ℓ=1, then p₁=0 and the unit off-diagonal term requires one rank-two effect, which can take η=−ω₁. For x=2 and ℓ=1 the p's sum to 1/3. The two equations involving ζ force both p's positive and ω₁=ω₂ because each nonzero summand must cancel its partner. The first off-diagonal contribution has modulus 5/3 and one η has modulus at most one. For x=ℓ=2 both p's vanish. Take η=1 on rank-two effects and η=0 on full-rank effects. Two unit phases can sum to −y for each y from zero to two.

For x≥3, let pⱼ=(x−ℓ)/(3x) when y=0, use η=0, take all x-th roots of unity as ωⱼ, and set ζⱼ=ωⱼ². The first and second powers both sum to zero, giving all cancellations. For x=3 and y>0, set p₁=p₂=(x−ℓ)/6 and p₃=0. Use ω₁=ω₂ and ζ₁=−ζ₂. The first two contributions on the first coordinates form a vector of length 2−(x−ℓ)/3 and the third a vector of length one. Their resultant magnitude ranges from at most one to at least ℓ. Rotate it to −y and use η=1 on rank-two effects and η=0 on full-rank effects.

For x≥4 and y>0, put pⱼ=p=(x−ℓ)/(3x) and divide the x terms into two groups of sizes ⌊x/2⌋ and ⌈x/2⌉. Within each group use one ω and the group's roots of unity as ζ, which cancels both equations involving the third coordinate. The two remaining vector lengths differ by at most one and sum to (2x+ℓ)/3≥ℓ. Choose their phases so the resultant is −y, and take η=1 on the rank-two effects and η=0 on the full-rank effects. This supplies the last family of exact realizations.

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

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Tomography.MUB;

internal sealed class MUBHadamardCompatibilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Hadamard atlases retain relative gauges when testing four-MUB compatibility.",
        H("MUB Hadamard Compatibility"),
        Blocks(
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-complex-square"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "ComplexSquare"),
                H("Complex square matrices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A square matrix over the complex numbers on a coordinate type n."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-entrywise-unit"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "EntrywiseUnit"),
                H("Unit squared entry norms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every entry of a rectangular complex matrix has squared norm one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-is-complex-hadamard"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "IsComplexHadamard"),
                H("Unnormalized complex Hadamard matrices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On a finite coordinate type with decidable equality, every entry "
                    + "has squared norm one and H times its adjoint equals the cardinality "
                    + "times the identity."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-hadamard-equivalent"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "HadamardEquivalent"),
                H("Row and column monomial equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Two complex square matrices are related by row and column "
                    + "permutations and multiplication by row and column phases of squared "
                    + "norm one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-hadamard-equivalent-refl"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "hadamardEquivalent_refl"),
                H("Reflexivity of Hadamard equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every complex square matrix is Hadamard equivalent to itself."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-hadamard-equivalent-trans"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "hadamardEquivalent_trans"),
                H("Transitivity of Hadamard equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Equivalence of H to K and of K to L implies equivalence of H to L."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-hadamard-equivalent-symm"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "hadamardEquivalent_symm"),
                H("Symmetry of Hadamard equivalence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If H is Hadamard equivalent to K, then K is Hadamard equivalent to "
                    + "H."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-hadamard-unbiased"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "HadamardUnbiased"),
                H("Flat transitions between matrices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every entry of the adjoint of H times K has squared norm equal to "
                    + "the finite coordinate cardinality."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-hadamard-unbiased-symm"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "hadamardUnbiased_symm"),
                H("Symmetry of flat transitions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If H and K have a flat transition in this sense, then K and H do as "
                    + "well."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-i6"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "I6"),
                H("Six-coordinate carrier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The coordinate type is the disjoint sum of two copies of Fin 3."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-mat6"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "Mat6"),
                H("Order-six complex matrices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A complex square matrix on the six-coordinate carrier I6."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-four-mubhadamard-witness"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "FourMUBHadamardWitness"),
                H("Three pairwise unbiased Hadamard matrices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A witness supplies three order-six complex Hadamard matrices, with "
                    + "a flat transition for every distinct pair."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-is-exact-hadamard-atlas"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "IsExactHadamardAtlas"),
                H("Exact atlas contract"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every order-six matrix H, H is complex Hadamard exactly when "
                    + "some atlas entry is Hadamard equivalent to H."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-has-lifted-four-mubwitness"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "HasLiftedFourMUBWitness"),
                H("Compatibility of lifted atlas entries"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Three matrices each have a Hadamard-equivalent representative in "
                    + "the atlas and have flat transitions for every distinct pair. "
                    + "Compatibility is tested on the lifted matrices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-nonempty-four-mubhadamard-witness-iff-lifted-atlas"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "nonempty_fourMUBHadamardWitness_iff_lifted_atlas"),
                H("Exact atlas reduction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For an exact atlas, a FourMUBHadamardWitness exists if and only if "
                    + "a lifted four-MUB witness exists over that atlas."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-no-four-mubhadamard-witness-of-no-lifted-atlas"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "no_fourMUBHadamardWitness_of_no_lifted_atlas"),
                H("Exclusion through an exact atlas"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If an exact atlas has no lifted four-MUB witness, then no "
                    + "FourMUBHadamardWitness exists."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-independent-hadamard-equivalence-does-not-preserve-unbiasedness"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "independent_hadamard_equivalence_does_not_preserve_unbiasedness"),
                H("Independent equivalence can change compatibility"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "There exist order-two complex Hadamard matrices H, K and L such "
                    + "that K and L are Hadamard equivalent, H and L are unbiased, and H "
                    + "and K are not unbiased. The witnesses are the order-two Fourier "
                    + "matrix and its row-phased partner."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-is-four-mubcontext-family"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "IsFourMUBContextFamily"),
                H("Four mutually unbiased projector contexts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Four rank-one contexts in dimension six have projector overlap "
                    + "one-sixth for every pair of outcomes from distinct contexts."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-four-mubcontexts-have-maximal-incompatibility"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "fourMUBContexts_have_maximal_incompatibility"),
                H("Maximal context incompatibility"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every distinct pair in a four-MUB context family has normalized "
                    + "incompatibility equal to one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-four-mubcontexts-have-pairwise-orthogonal-planes"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "fourMUBContexts_have_pairwise_orthogonal_planes"),
                H("Orthogonal centered context planes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If every context in a four-MUB family is a record measurement, then "
                    + "distinct contexts have orthogonal centered projector planes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create(
                    "mub-compat-four-mubcontexts-have-commutator-sum-ten"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Tomography/MUB/MUBHadamardCompatibility."
                    + "fourMUBContexts_have_commutator_sum_ten"),
                H("Aggregate commutator square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For distinct contexts in a dimension-six four-MUB family, the sum "
                    + "over all pairs of outcomes of the Hilbert-Schmidt square of their "
                    + "projector commutator equals ten."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Block unbiased ranks for binary POVMs and qubits"), Blocks(
                Paragraph(Text(
                    "Shaari, Nasir and Mancini ask which rank profiles "
                    + "admit block mutually unbiased pairs. For nonzero "
                    + "finite effects Mᵢ=AᵢAᵢ* and Nⱼ=BⱼBⱼ* use injective "
                    + "factors and ranks rᵢ,sⱼ. Their condition is that "
                    + "Aᵢ*NⱼAᵢ=τEᵢⱼ with τ=γ²>0 common and Eᵢⱼ an "
                    + "orthogonal projection of rank min(rᵢ,sⱼ). "
                    + "Summing the traces of all blocks gives "
                    + "D=τΣᵢⱼ min(rᵢ,sⱼ), since ΣᵢMᵢ=ΣⱼNⱼ=I. "
                    + "These are the exact rank conditions in "),
                    Ref("D5/L/Divergence/shaarinasirmancini2026block"), Text(".")),
                Paragraph(Text(
                    "For two binary POVMs in dimension D, summing the "
                    + "two projection compressions gives Aᵢ*Aᵢ≤2τI. "
                    + "Hence every effect in either POVM is at most 2τI. "
                    + "If all four effects have full rank, every "
                    + "compression projection is identity. This forces "
                    + "each effect to equal I/2 and τ=1/4. Otherwise "
                    + "exchange and relabel so M₀ has the globally "
                    + "smallest rank r<D. Its two compressions are "
                    + "identity on its support, so M₀=2τP for a "
                    + "rank-r projection P. Positivity of I−M₀ gives "
                    + "2τ≤1. The same complement has eigenvalue one, "
                    + "so its upper bound gives 2τ≥1. Thus the first "
                    + "measurement is projective and τ=1/2.")),
                Paragraph(Text(
                    "For either projection effect, the two conditional "
                    + "compression projections sum to two times identity "
                    + "and therefore both are identity. Thus the opposite "
                    + "effects have diagonal blocks I_r/2 and I_(D−r)/2 "
                    + "and off-diagonal blocks C and −C. Their eigenvalues "
                    + "are pairs 1/2±σ_l for the singular values σ_l of C "
                    + "and |D−2r| extra values 1/2. They are positive "
                    + "semidefinite exactly for ‖C‖≤1/2. If k singular "
                    + "values equal 1/2, their ranks are both D−k with "
                    + "0≤k≤min(r,D−r). Conversely any such C gives the "
                    + "required maximal-rank blocks. A rectangular "
                    + "partial isometry of rank k scaled by 1/2 realizes "
                    + "every allowed profile.")),
                Paragraph(Text(
                    "For dimension two with arbitrary positive ranks, "
                    + "suppose one measurement has all m effects full "
                    + "rank. Then every effect of rank s in the other "
                    + "measurement must equal mτ times a rank-s projection, "
                    + "by summing its m full compression projections. "
                    + "These projections sum to a scalar matrix. Each "
                    + "rank-two projection is identity, and the rank-one "
                    + "Bloch vectors must sum to zero. This happens "
                    + "exactly when the rank-one count is zero or at "
                    + "least two. A regular polygon or an antipodal "
                    + "pair realizes the required vectors. Take the "
                    + "full-rank measurement uniform at I/m and scale "
                    + "the projections in the other measurement by "
                    + "the reciprocal of their scalar sum.")),
                Paragraph(Text(
                    "If both qubit measurements contain both ranks, "
                    + "write m,n for the total counts and u,v for their "
                    + "positive full-rank counts. Every full-rank block "
                    + "satisfies MᵢNⱼ=τI. Thus within each side all "
                    + "full effects coincide, say M and N=τM⁻¹. "
                    + "Each rank-one effect is a projection times nτ "
                    + "or mτ respectively. The averages of those "
                    + "projections are positive trace-one multiples of "
                    + "I−uM and I−vN. Their Bloch vectors are oppositely "
                    + "directed, or zero, because M and its positive "
                    + "reciprocal have opposite traceless directions. "
                    + "Hence their trace overlap is at most 1/2. "
                    + "Yet each rank-one pair has overlap "
                    + "1/(mnτ)=(mn+uv)/(2mn)>1/2 by the trace "
                    + "identity, which excludes these profiles.")),
                Paragraph(Text(
                    "The remaining qubit case has one entire rank-one "
                    + "measurement, with m≥2 outcomes, and the other "
                    + "has b rank-one and v full-rank effects. Here "
                    + "τ=2/(mn) for n=b+v. Summing the first normalized "
                    + "rank-one projections gives mI/2. Each opposite "
                    + "effect has expectation 1/n on every such "
                    + "projection and hence trace 2/n. Its Bloch vector "
                    + "in the form (I+q·σ)/n is orthogonal to the span "
                    + "of the first vectors, has length one for rank "
                    + "one and length strictly less than one for rank "
                    + "two. The two vector families each sum to zero. "
                    + "Conversely these conditions give every block its "
                    + "required rank and squared singular value τ.")),
                Paragraph(Text(
                    "If m is even, choose its vectors in antipodal "
                    + "pairs on a line. The opposite measurement can "
                    + "place b unit vectors in the perpendicular plane "
                    + "with sum zero whenever b=0 or b≥2. For b=1, "
                    + "at least two full-rank vectors are necessary by "
                    + "the triangle inequality and suffice by equal "
                    + "cancellation of the single unit vector. If m is "
                    + "odd, its zero-sum unit vectors span at least "
                    + "a plane, leaving at most a line. Unit vectors "
                    + "on that line have an integer signed sum. For "
                    + "odd b the modulus is at least one, so v≥2 is "
                    + "necessary. For even b, antipodal pairs suffice. "
                    + "For odd b and v≥2, use an imbalance of exactly "
                    + "one and cancel it by v equal vectors of length "
                    + "1/v. A regular polygon for the first measurement "
                    + "realizes all these choices in dimension two.")))),
            new DocumentBlock.Section(H("Block unbiased ranks with one binary qutrit measurement"), Blocks(
                Paragraph(Text(
                    "Let τ be the common squared singular value and S=Σᵢⱼ min(rᵢ,sⱼ). The"
                    + " same projection-compression argument gives τ=d/S, tr Mᵢ=τΣⱼ min(rᵢ,sⱼ),"
                    + " and tr Nⱼ=τΣᵢ min(rᵢ,sⱼ). The following conditions use positive ranks"
                    + " and allow repeated effects at distinct outcome labels.")),
                Paragraph(Text(
                    "In any dimension, if both measurements have a full-rank effect, one"
                    + " measurement must consist entirely of full-rank effects. For full-rank M"
                    + " and N the block condition gives N=τM⁻¹. Summing the traces of all blocks"
                    + " involving N gives tr N=τΣᵢ rᵢ, and the analogous sum gives tr M=τΣⱼ sⱼ."
                    + " Cauchy–Schwarz for the eigenvalues of M and their reciprocals yields (Σᵢ"
                    + " rᵢ)(Σⱼ sⱼ)≥d²/τ. However, rᵢsⱼ≤d min(rᵢ,sⱼ) for every pair, strictly"
                    + " when both ranks are proper. If both measurements have a proper-rank"
                    + " effect, summation gives a strict upper bound dS=d²/τ, a contradiction.")),
                Paragraph(Text(
                    "If all m effects on the first side have rank d, summing Bⱼ*MᵢBⱼ=τI over"
                    + " i gives Nⱼ=mτPⱼ with Pⱼ a projection of rank sⱼ. Thus the opposing ranks"
                    + " are feasible exactly when projections Pⱼ of those ranks sum to (Σⱼ sⱼ)/d"
                    + " times identity. Given these projections, take Mᵢ=I/m and Nⱼ=dPⱼ/(Σⱼ sⱼ)."
                    + " The smaller Gram matrix of every overlap is τI with τ=d/(mΣⱼ sⱼ).")),
                Paragraph(Text(
                    "Suppose the binary effects E and F=I−E have ranks a<b and some opposing"
                    + " rank is at least b. The common spectral subspace R where 0<E<I has"
                    + " dimension w=a+b−d. The two support compressions of that opposing effect"
                    + " are τ times the inverses of E and F on their respective supports. On R"
                    + " this forces E=F=I/2. Write T(s)=min(a,s)/a−min(b,s)/b, which is"
                    + " nonnegative and is zero exactly for s≥b. The row trace identities give"
                    + " (a−w/2)/a−(b−w/2)/b=τΣⱼ T(sⱼ)≥0. Since a<b, this forces w=0 and every"
                    + " sⱼ≥b. If E and F were assumed projective, the same trace comparison"
                    + " applies directly with w=0.")),
                Paragraph(Text(
                    "For complementary projections of unequal ranks, τ=1/n for n opposing"
                    + " effects. These effects have diagonal blocks I_a/n and I_b/n and"
                    + " normalized off-diagonal blocks Cⱼ with Σⱼ Cⱼ=0. A singular-value"
                    + " decomposition gives positivity exactly for contractions Cⱼ, and rank"
                    + " d−kⱼ where kⱼ is the number of unit singular values. For n=1 the"
                    + " opposing rank must be d. For n=2 the ranks must agree, realized with"
                    + " opposite contractions. For n≥3 every tuple in [b,d]ⁿ occurs. Use"
                    + " rectangular diagonal Cⱼ with exactly the first kⱼ coordinates on the"
                    + " unit circle. In each coordinate with two or more unit entries, use roots"
                    + " of unity there and zero elsewhere. If exactly one entry must be a unit,"
                    + " use 1 and distribute −1/(n−1) over the other entries. Where no unit is"
                    + " required, use zeros. This fixes the ranks and makes the sum zero.")),
                Paragraph(Text(
                    "In complex dimension three, let x,y,z count ranks 1,2,3 on the opposing"
                    + " side, n=x+y+z≥1, and ℓ=y+z. The feasible profiles for each unordered"
                    + " binary rank pair are as follows. For (1,1) and (1,3) none occur. For"
                    + " (1,2), require x=0 and either n≥3 or y≠1. For (2,2), require"
                    + " (x,y,z)=(1,1,0), or x=2 and ℓ=2, or x≥3 and ℓ≤x. For (2,3), require x≥3"
                    + " and y=z=0. For (3,3), require x=y or max(x,y)≥3.")),
                Paragraph(Text(
                    "The pair (1,1) cannot sum to identity, and (1,2) is projective, so the"
                    + " preceding criteria settle both cases. For (1,3) an opposing full-rank"
                    + " effect is impossible by the unequal-rank result. If all sⱼ≤2, then tr"
                    + " E=nτ=3n/(n+Σⱼ sⱼ)≥1 for the rank-one effect E. Since E≤I, this forces an"
                    + " eigenvalue one, contradicting the full rank of I−E.")),
                Paragraph(Text(
                    "For (2,3) an opposing full-rank effect is again excluded. For sⱼ≤2 both"
                    + " Gram matrices on the domain of Bⱼ equal τI, so Nⱼ=2τPⱼ and"
                    + " Pⱼ(E−I/2)Pⱼ=0. The trace identity gives tr E=3/2. Its two positive"
                    + " eigenvalues are strictly below one because F has full rank, so both"
                    + " exceed 1/2. A two-dimensional subspace must meet their positive spectral"
                    + " subspace and cannot have zero compression of E−I/2. Thus every sⱼ=1 and"
                    + " x≥3. Conversely, take E=diag(3/4,3/4,0) and Nⱼ=(3/x)vⱼvⱼ* for"
                    + " vⱼ=(1,ωʲ,ω²ʲ)/√3 and ω a primitive x-th root. Fourier sums give"
                    + " normalization and every vⱼ has E-expectation 1/2.")),
                Paragraph(Text(
                    "For (3,3), use the scalar sum of projections. Express rank-two"
                    + " projections as I minus rank-one projections. The required equality"
                    + " becomes Σᵢ₌₁ˣ Pᵢ−Σⱼ₌₁ʸ Qⱼ=((x−y)/3)I with all these projections rank"
                    + " one. For x=y, pair identical projections. For x>y, the positive sum of"
                    + " the Pᵢ must have rank three, so x≥3. Conversely, put all Qⱼ on the first"
                    + " coordinate, set δ=(x−y)/3, and take the Pᵢ on the unit vectors"
                    + " (√(y+δ),√δ ωⁱ,√δ ω²ⁱ)/√x for ω a primitive x-th root. Their projections"
                    + " sum to diag(y+δ,δ,δ). The case y>x follows by exchanging P and Q.")),
                Paragraph(Text(
                    "For (2,2), E and F each have one zero eigenvalue, so there is one"
                    + " eigenvalue one of E. The trace identity gives tr E=3/2. In a common"
                    + " eigenbasis E=diag(1,0,1/2), and τ=3/[2(x+2ℓ)]. If an opposing effect has"
                    + " rank at most two it is 2τP, with P(E−I/2)P=0 as above. A rank-two range"
                    + " contains the third coordinate line because its image in the first two"
                    + " coordinates is totally isotropic for diag(1,−1), hence has dimension at"
                    + " most one. Its unit line there has equal moduli on the two coordinates."
                    + " Thus every rank-two effect has diagonal τ(1,1,2), with only the (1,2)"
                    + " off-diagonal entry τη and its conjugate, where |η|=1. For rank three,"
                    + " the two support compressions force the same form with |η|<1. Conversely"
                    + " these forms give τ times the binary support projections as the two"
                    + " ambient Gram matrices.")),
                Paragraph(Text(
                    "Write a rank-one effect as 2τvv* with v=(a,aω̄,√p ζ̄), a=√((1−p)/2),"
                    + " 0≤p≤1 and |ω|=|ζ|=1. These are exactly the allowed rank-one effects, up"
                    + " to the irrelevant overall phase. Normalization is equivalent to"
                    + " Σpⱼ=(x−ℓ)/3, Σ(1−pⱼ)ωⱼ+Σηⱼ=0, Σaⱼ√pⱼ ζⱼ=0 and Σaⱼ√pⱼ ζⱼω̄ⱼ=0. The first"
                    + " identity matches the third diagonal and then the other diagonals follow"
                    + " from τ. In particular ℓ≤x.")),
                Paragraph(Text(
                    "The case x=0 contradicts n≥1. For x≤2 and ℓ=0, the total rank is too"
                    + " small. If x=ℓ=1, then p₁=0 and the unit off-diagonal term requires one"
                    + " rank-two effect, which can take η=−ω₁. For x=2 and ℓ=1 the p's sum to"
                    + " 1/3. The two equations involving ζ force both p's positive and ω₁=ω₂"
                    + " because each nonzero summand must cancel its partner. The first"
                    + " off-diagonal contribution has modulus 5/3 and one η has modulus at most"
                    + " one. For x=ℓ=2 both p's vanish. Take η=1 on rank-two effects and η=0 on"
                    + " full-rank effects. Two unit phases can sum to −y for each y from zero to"
                    + " two.")),
                Paragraph(Text(
                    "For x≥3, let pⱼ=(x−ℓ)/(3x) when y=0, use η=0, take all x-th roots of"
                    + " unity as ωⱼ, and set ζⱼ=ωⱼ². The first and second powers both sum to"
                    + " zero, giving all cancellations. For x=3 and y>0, set p₁=p₂=(x−ℓ)/6 and"
                    + " p₃=0. Use ω₁=ω₂ and ζ₁=−ζ₂. The first two contributions on the first"
                    + " coordinates form a vector of length 2−(x−ℓ)/3 and the third a vector of"
                    + " length one. Their resultant magnitude ranges from at most one to at"
                    + " least ℓ. Rotate it to −y and use η=1 on rank-two effects and η=0 on"
                    + " full-rank effects.")),
                Paragraph(Text(
                    "For x≥4 and y>0, put pⱼ=p=(x−ℓ)/(3x) and divide the x terms into two"
                    + " groups of sizes ⌊x/2⌋ and ⌈x/2⌉. Within each group use one ω and the"
                    + " group's roots of unity as ζ, which cancels both equations involving the"
                    + " third coordinate. The two remaining vector lengths differ by at most one"
                    + " and sum to (2x+ℓ)/3≥ℓ. Choose their phases so the resultant is −y, and"
                    + " take η=1 on the rank-two effects and η=0 on the full-rank effects. This"
                    + " supplies the last family of exact realizations.")))),
            new DocumentBlock.Section(H("Qutrit block unbiasedness with uniform rank two"), Blocks(
                Paragraph(Text(
                    "Consider two POVMs on complex C³ with positive ranks. Let the first have"
                    + " n effects, all of rank two. Let x,a,z count the rank-one, rank-two and"
                    + " full-rank effects of the second. The following conditions decide block"
                    + " mutual unbiasedness for this entire class. In each case n≥2.")),
                Paragraph(Text(
                    "When z=0 and a=0, feasibility is equivalent to x≥3. When z=0 and a≥1,"
                    + " require x≥a and (x,a)≠(2,1). When z≥1 and a≥1, require x≥a+z. If z=1 and"
                    + " x=a+1, also require even n. When z≥1 and a=0, exclude z=1 with x=1 or 2."
                    + " For n=2 also require x≥z in that last case.")),
                Paragraph(Text(
                    "Use τ for the common squared nonzero overlap singular value. Since every"
                    + " effect pair contributes τ times the smaller rank to the trace sum,"
                    + " τ=3/[n(x+2a+2z)].")),
                Paragraph(Text(
                    "Normalize the all-rank-two effects to B_j=n N_j, so their sum is nI and"
                    + " they have trace 3. Every opposing effect of rank r≤2 is nτ P_i, since"
                    + " summing the smaller overlaps against all n test effects gives nτ I_r."
                    + " Write every other opposing effect as nτ C_i, with C_i positive definite"
                    + " and trace 2. The normalized opposing sum is sI for s=(x+2a+2z)/3. The"
                    + " exact overlap equations are P_i B_j P_i=P_i for every r≤2, and B_j^(1/2)"
                    + " C_i B_j^(1/2)=P_supp(B_j) for r=3. These equations give the scalar"
                    + " identity on the smaller Gram space, including the required maximal"
                    + " overlap rank. Conversely divide B_j by n and P_i or C_i by s to"
                    + " recover the two POVMs and common value τ.")),
                Paragraph(Text(
                    "If a≥1, each B_j compresses to identity on an opposing rank-two plane."
                    + " Interlacing with eigenvalues 1,1 forces its middle eigenvalue to be one."
                    + " Trace three and rank two then give spectrum 2,1,0."
                    + " Thus B_j=I+H_j with H_j having eigenvalues 1,0,−1. Write R_j=ker H_j."
                    + " Every opposing rank-two plane contains R_j: projecting a neutral plane"
                    + " to R_j⊥ leaves a totally isotropic subspace of the nondegenerate form of"
                    + " signature (1,1), of dimension at most one, so the plane meets R_j in its"
                    + " whole line.")),
                Paragraph(Text(
                    "For a≥1 and z=0, evaluate the opposing sum at any R_j to obtain s≥a and x≥a. At"
                    + " (x,a)=(2,1) the sum of two rank-one projections would equal (4/3)I−P of"
                    + " full rank, which is impossible. For the converse let all rank-two"
                    + " projections be the fixed real coordinate plane P. If x=a, take the x"
                    + " rank-one projections onto its orthogonal line. Otherwise x>a and x≥3."
                    + " For j=0,…,x−1 use real unit vectors u_j=(sqrt(2(x−a)/(3x))cos(2π j/x),"
                    + " sqrt(2(x−a)/(3x))sin(2π j/x), sqrt(s/x)). The Fourier sum gives Σ u_j"
                    + " u_j* = sI−aP. For the other POVM choose H_j with blocks [[0, i v_j],[-i"
                    + " v_j^T,0]] in P⊕P⊥, where the v_j are real unit polygon vectors summing"
                    + " to zero, including antipodes for n=2. Then H_j has eigenvalues 1,0,−1,"
                    + " vanishes on compressing to P, and has zero expectation on each real u_j."
                    + " Therefore B_j supplies the required block Gram matrices.")),
                Paragraph(Text(
                    "Suppose a≥1 and z≥1. Average the full opposing C_i to C. Every fixed B_j"
                    + " satisfies B_j^(1/2) C B_j^(1/2)=P_supp(B_j), and hence C^(1/2)B_j"
                    + " C^(1/2) is an orthogonal projection by the equality of positive spectra."
                    + " Averaging yields C≤I. For any unit vector u on the eigenvalue-one line"
                    + " R_j of B_j we have ⟨u,Cu⟩=1, so all R_j lie in the eigenspace of C at one. It is a"
                    + " single line R since C is positive definite of trace two. Thus all H_j"
                    + " are traceless Hermitians of eigenvalues ±1 on R⊥ with sum zero, and all"
                    + " P_i of rank two contain R. Evaluating on R gives Σ_i rank-one ||P_R"
                    + " u_i||²=s−a−z=(x−a−z)/3, so x≥a+z. In the boundary x=a+z, all rank-one"
                    + " vectors lie on R⊥. For odd n the qubit Bloch directions of the H_j span"
                    + " at least two real dimensions (a collinear unit family summing to zero"
                    + " has even cardinality). Every neutral line in R⊥ then lies in one of two"
                    + " orthogonal rays, since its Bloch vector is orthogonal to this span. The"
                    + " span cannot be three-dimensional when an opposing rank-two effect"
                    + " exists. Thus on these two rays the sums of the rank-one and rank-two"
                    + " projections in R⊥ are integers b_1,b_2. The positive definite C=(sI−sum"
                    + " P_i)/z forces b_i<s=x. Since b_1+b_2=x+a=2x−z, the case z=1 is"
                    + " impossible for odd n.")),
                Paragraph(Text(
                    "For sufficiency with z≥1 write d=x−a−z and r=d/3, so s=a+z+r. Choose a"
                    + " basis (e1,e2,e3) with R=C e3 and put every opposing rank-two projection"
                    + " on span(e1,e3). On span(e1,e2), choose H_j=[[0,ω_j],[conj(ω_j),0]],"
                    + " extended by zero on R, with n-th roots of unity ω_j. The two coordinate"
                    + " lines in R⊥ are neutral. Split the x rank-one vectors into two groups."
                    + " In group i each vector lies in span(e_i,e3), and let r_i be its group’s"
                    + " total squared R component. Choose the constant squared R component"
                    + " r_i/x_i within that group and use roots of unity on the R coefficient,"
                    + " so the mixed matrix entries cancel whenever x_i≥2. When r_i=0 the"
                    + " vectors are just e_i. We need r_1+r_2=r, r_i≤x_i, and M_1=a+x_1−r_1"
                    + " satisfy s−z<M_1<s. The other diagonal M_2=x_2−r_2 has M_1+M_2=2s−z and"
                    + " automatically also lies in this interval. Set every full effect to"
                    + " C=diag((s−M_1)/z,(s−M_2)/z,1) in the normalized coordinates. This has"
                    + " trace 2, positive plane diagonal summing to one, so its expectation on"
                    + " every positive eigenline of H_j is 1/2. Its compression satisfies the"
                    + " full-effect overlap equations.")),
                Paragraph(Text(
                    "For z≥2, or for z=1 and noninteger r, choose x_1=floor(r)+1, r_1=0,"
                    + " x_2=x−x_1, r_2=r. Then M_1=a+floor(r)+1 lies strictly between a+r and"
                    + " a+z+r, and x_2≥2 with r≤x_2. For z=1 and integer r≥1 choose x_1=r+1,"
                    + " x_2=a+2r, r_1=1/2, r_2=r−1/2. Both groups contain at least two vectors"
                    + " and M_1=a+r+1/2 is strictly between the bounds. In the remaining"
                    + " admissible case z=1,d=0,n even, instead take H_j=±diag(1,−1,0) equally"
                    + " often. Allocate the (a+x) plane lines from rank-one supports and from"
                    + " the plane components of rank-two supports equally around the equator"
                    + " using all (a+x)-th roots of unity, with each rank-two plane additionally"
                    + " containing R. Their sum on R⊥ is (a+x)I/2. Choose C=diag(1/2,1/2,1), and"
                    + " all normalization and overlap constraints hold.")),
                Paragraph(Text(
                    "When a=z=0 the rank of the opposing sum requires x≥3. Take the rank-one"
                    + " opposing projections onto a real unit tight frame of x vectors with"
                    + " coordinates sqrt(2/3)cos(2πj/x),sqrt(2/3)sin(2πj/x),1/sqrt3. Take pure"
                    + " imaginary H_j corresponding to real antisymmetric 3×3 matrices, of"
                    + " eigenvalues 1,0,−1, summing to zero by regular unit polygon directions"
                    + " in the linear cross-product representation. Then real-vector"
                    + " expectations of H_j vanish.")),
                Paragraph(Text(
                    "For a=0 and z≥1, use P_i for the normalized rank-one projections and let S=ΣP_i,"
                    + " s=(x+2z)/3, C=(sI−S)/z. The earlier argument using the full effects"
                    + " shows 0<C≤I, tr C=2. More precisely, every B_j is"
                    + " C^(−1/2)(I−Q_j)C^(−1/2) with Q_j a rank-one projection and ΣQ_j=n(I−C)."
                    + " The representation follows from the Gram projection identity and"
                    + " averaging all full opposing effects. Therefore n=2 forces rank(I−C)≤2,"
                    + " so C has an eigenvalue one and positivity of S gives x≥z. If z=1,x=1,"
                    + " then s=1 and C=I−P_1 is singular. If z=1,x=2, then s=4/3 and S has a"
                    + " kernel since it is a sum of only two rank-one projections, which forces"
                    + " an eigenvalue 4/3 of C, contradicting C≤I.")),
                Paragraph(Text(
                    "For n≥3 and z≥2 choose nonnegative integers x_1,x_2,x_3 summing to x and"
                    + " differing by at most one. Use x_i copies of the coordinate projection"
                    + " P_{e_i}. Then C has entries c_i=(s−x_i)/z in (0,1]. Indeed x_i−x/3 is"
                    + " between −2/3 and 2/3, and z≥2 gives s−z≤x_i<s. Choose unit vectors v_j"
                    + " with squared coordinate amplitudes 1−c_i and phase powers 0,1,2 of all"
                    + " n-th roots of unity. Then Q_j=v_jv_j* sum to n(I−C), and each resulting"
                    + " B_j has every diagonal entry one, hence trace three and the correct"
                    + " overlap with every rank-one effect. Use C for every full effect. The"
                    + " same construction with x=0 works for z=1,n≥3, since C=(2/3)I.")),
                Paragraph(Text(
                    "For z=1 and x≥3, the previous coordinate-plane construction for z≥1"
                    + " applies verbatim with a=0: r=(x−1)/3>0. When r is noninteger,"
                    + " x_1=floor(r)+1 and x_2=x−x_1≥2 suffice. When r is a positive integer,"
                    + " take x_1=r+1, x_2=2r, r_1=1/2 and r_2=r−1/2, so both groups have at"
                    + " least two vectors. For n=2,z≥2 and x≥z, the previous construction also"
                    + " works with a=0. The counts x_1=floor(r)+1, x_2=x−x_1 and r_1=0,r_2=r"
                    + " suffice whenever x_2≥2. If x_2=1, then x=z=2 and r=0, so the single"
                    + " vector on each plane line requires no cancellation.")))),
            new DocumentBlock.Section(H("Mixed rank-one and rank-two qutrit outcomes"), Blocks(
                Paragraph(Text(
                    "Consider two finite qutrit POVMs with ranks one and two, each having a"
                    + " rank-two effect. Let (a,b),(c,d) count the ranks (one,two), let"
                    + " m=a+b,n=c+d and put p=b/m,q=d/n. Feasibility requires pq≤1/2 and"
                    + " 3(p+q)−pq≥1. In addition, if a≤2 then p≥1/(3−q), and if c≤2 then"
                    + " q≥1/(3−p). The upper boundary pq=1/2 is feasible exactly when m,n≥2.")),
                Paragraph(Text(
                    "The common squared overlap value is τ=3/(mn+bd). Normalize X_i=E_i/(nτ),"
                    + " Y_j=F_j/(mτ) so the squared overlap value is k=(1+pq)/3 and the operator"
                    + " sums are mkI and nkI. Rank-one X_i and Y_j are projections. By summing"
                    + " the small Gram projections, a rank-two X has spectrum in [q,1] on its"
                    + " support P, with trace 1+q. A rank-two Y has spectrum in [p,1] on its"
                    + " support, with trace 1+p. For any such pair the compression of Y to P"
                    + " equals k times the inverse of X on P. On a unit vector in the"
                    + " intersection of their support planes the Y expectation is therefore"
                    + " between p and k/q. Also tr Y≥k tr(X|P)⁻¹≥4k/(1+q). These give the two"
                    + " main bounds.")),
                Paragraph(Text(
                    "In the original scaling let V be the sum of the d rank-two effects on"
                    + " the second side. For each E_i the Gram identity gives E_i^(1/2) V"
                    + " E_i^(1/2)=dτ times its support projection. The reversed positive Gram"
                    + " has the same eigenvalues. Summing over i gives V≤mdτ I. If c≤2 then I−V"
                    + " has rank at most two, so V has eigenvalue one and mdτ≥1. This gives"
                    + " q≥1/(3−p). Exchanging the two sides gives the bound when a≤2.")),
                Paragraph(Text(
                    "For upper-boundary attainability, mn=2bd forces one of m,n even. When"
                    + " both counts are at least two, take rank-one qubit effects of weights 2/m"
                    + " and 2/n. Use antipodal Bloch vectors with equal multiplicities on an"
                    + " even side and a zero-sum polygon on the orthogonal Bloch circle for the"
                    + " other side. Their squared overlap singular values are all 2/(mn). Append"
                    + " weight 1/b or 1/d on a common perpendicular line for every designated"
                    + " rank-two effect. Both sums are I and the appended coordinate also has"
                    + " squared overlap value 1/(bd)=2/(mn). A singleton on either side could"
                    + " not have rank two and sum to I.")),
                Paragraph(Text(
                    "For 0<p,q<1 on the upper boundary, every vector in the intersection of"
                    + " opposing support planes attains equality in p≤⟨Y⟩≤k/q. It belongs to the"
                    + " simple q-eigenline of X and to the simple p-eigenline of Y. Thus all"
                    + " rank-two effects share the same smaller eigenline L. Their weights there"
                    + " already give the entire normalization on that line because pq=k. All"
                    + " rank-one effects annihilate L. The restrictions to L⊥ are rank-one"
                    + " projections whose sums are mI/2 and nI/2, with squared overlaps 1/2. The"
                    + " last identity follows directly from the rank-one Gram or by subtracting"
                    + " the L contribution from the rank-two pair trace. This describes every"
                    + " genuinely mixed pair at equality.")),
                Paragraph(Text(
                    "If a=c=1 and b,d≥2, feasibility holds exactly for {b,d}={2,3}. To prove"
                    + " necessity, V=I−βP_v with β=mτ∈(0,1) and v unit. Apply opposite"
                    + " congruences by V^(1/2) and V^(−1/2) to E and F. They preserve each"
                    + " overlap by using oppositely transformed full-column-rank factors. In"
                    + " these coordinates every E is dτ times a projection, and the rank-one F"
                    + " is βP_v/(1−β). The rank-two E planes include two distinct ones since"
                    + " their sum is positive definite. Every rank-two transformed F gives zero"
                    + " compression on each such plane after subtracting I/d. Any nonzero"
                    + " Hermitian three-by-three matrix with two such planes has rank two, with"
                    + " eigenvalues of opposite signs and a one-dimensional kernel contained in"
                    + " both planes. Indeed relative to one plane the matrix has blocks"
                    + " [[0,u],[u*,s]]. For u=0 it has only one zero-compression plane. For u≠0"
                    + " the kernel is a line, and the form on its two-dimensional orthogonal"
                    + " complement has opposite signs. Thus all rank-two E planes contain a"
                    + " common L and have form L+Cx_i.")),
                Paragraph(Text(
                    "Write dτP_w for the rank-one transformed E. Its overlap with the"
                    + " rank-one transformed F gives |v*w|²=(1−β)/(dβ) strictly between zero and"
                    + " one. Completeness gives V=dτ(bP_L+ΣP_{x_i}+P_w). Off-diagonal blocks"
                    + " between L and L⊥ of βP_v and dτP_w cancel. If both vanish, the overlap"
                    + " implies v,w both lie in L⊥. The diagonal on L then gives bdτ=1."
                    + " Otherwise the components of v,w in L⊥ are parallel. Evaluating the sum"
                    + " on a perpendicular unit vector in L⊥ gives 1≤bdτ. The upper bound"
                    + " implies equality. Now (b+1)(d+1)=2bd becomes (b−1)(d−1)=2, and the"
                    + " upper-boundary construction proves sufficiency. There is also no pair"
                    + " with exactly three outcomes on each side in this sector. When one"
                    + " rank-one count is zero, the uniform rank-two classification excludes the"
                    + " possibilities. With positive rank-one counts, either both have one,"
                    + " excluded here, or a side has two, excluded by the additional bound for"
                    + " that side.")),
                Paragraph(Text(
                    "For the lower boundary 3(p+q)−pq=1, equality in the compression trace"
                    + " bound forces every rank-two X and Y onto the same plane P. The inverse"
                    + " trace inequality makes each scalar on P, with weights A=(1+q)/2 and"
                    + " B=(1+p)/2. Then AB=k and (1−A)(1−B)=k/2. Positive overlap with the"
                    + " opposite plane lets each first rank-one unit vector be written as (√A"
                    + " u_i,√(1−A)) after choosing its phase, and each second as (√B"
                    + " v_j,√(1−B)), where u_i,v_j are unit vectors in C². Completeness is"
                    + " equivalent to the two zero sums and the identities Σu_i u_i*=aI/2 and"
                    + " Σv_j v_j*=cI/2. Expansion of each rank-one overlap gives |u_i* v_j|²+√2"
                    + " Re(u_i* v_j)=1/2. The same equations suffice by reversing the"
                    + " construction.")),
                Paragraph(Text(
                    "If 4 divides both a and c, use equal repetitions of ±e₁,±e₂ for the"
                    + " first family and i(±e₁±e₂)/√2 with independent signs for the other. If 3"
                    + " divides a, repeat the real unit triangle"
                    + " U={(1,0),(−1/2,√3/2),(−1/2,−√3/2)}. For the second family build blocks"
                    + " of sizes three and four against the fixed triangle. In size three use ζU"
                    + " for ζ=(−1+i√7)/(2√2). A real inner product λ of two triangle vectors is"
                    + " 1 or −1/2, and λ²−λ/2=1/2. For size four take x=(0,1/√10),"
                    + " y=(1/√2,√(2/5)), z=(1/√2,−√(2/5)), and vectors x±iy,−x±iz. Their sum"
                    + " vanishes, their squared norms are one, and their projectors sum to 2I as"
                    + " the two real matrices xxᵀ+yyᵀ and xxᵀ+zzᵀ sum to I. Against u=(u₁,u₂) in"
                    + " U the cross expression is 1/2±(2u₁u₂+u₂)/√5=1/2. Concatenate any numbers"
                    + " of the two blocks. The lower boundary in counts is (a−2b)(c−2d)=8bd with"
                    + " a>2b,c>2d. When a=3, b=1 and c=10d, which is always a sum of threes and"
                    + " fours. This settles the lower boundary with exactly three rank-one"
                    + " effects on either side.")),
                Paragraph(Text(
                    "There is a family in the strict interior when p=q, both a and c are"
                    + " divisible by three, and 3−2√2<p<(3−√5)/2. Let λ₊≥λ₋ be the roots of"
                    + " λ²−(1+p)λ+k=0. The interval ensures positive real roots with p<λ₋. Use"
                    + " rank-two X=diag(λ₊,λ₋,0), Y=diag(λ₋,λ₊,0) on their designated labels."
                    + " Set u₁=(k−pλ₊)/(1−p), u₂=(k−pλ₋)/(1−p), B=k/(1−p) and A=√(u₁u₂). All"
                    + " three weights u₁,u₂,B are positive and sum to one. Put ω=exp(2πi/3) and"
                    + " choose a unit g with real part A/(2B), which is possible since"
                    + " A²=k(k−p)/(1−p)². Use equal counts of each phase j∈{0,1,2} of (√u₁,√u₂"
                    + " ω^j,√B ω^(2j)) and (√u₂,√u₁ ω^j,−g√B ω^(2j)) as the two rank-one"
                    + " families.")),
                Paragraph(Text(
                    "Fourier cancellation makes the normalized sums mkI and nkI. The rank-two"
                    + " pair product is diag(k,k,0) and the opposing rank-one expectations of"
                    + " the rank-two effects are λ₊u₂+λ₋u₁=k. For each pair of rank-one rays"
                    + " their inner product is A+Aω^t−Bgω^(2t) for the phase difference t. The"
                    + " cyclic correlation is A²−AB(g+ḡ)=0, so the squared modulus is constant"
                    + " on the three phases, with value 2A²+B²=k since 3k−2p=(1−p)². The case"
                    + " p=1/4 gives a pair of four-outcome measurements with counts (3,1) on"
                    + " both sides.")))),
            new DocumentBlock.Section(H("Five rank-one effects on the qutrit lower boundary"), Blocks(
                Paragraph(Text(
                    "At the lower mixed-rank boundary, suppose the first side has five rank-one effects. The"
                    + " profile (a,b)=(5,1), (c,d)=(14,3) is impossible. All lower-boundary profiles with five"
                    + " rank-one effects and with c divisible by three are feasible. Indeed b=2 gives c=18d, and b=1"
                    + " gives c=14d/3, which is divisible by three precisely when d is a multiple of nine. The proof"
                    + " uses the centered unit tight frame equivalence above, permitting repeated outcomes.")),
                Paragraph(Text(
                    "For unit w write ww*=(I+r(w)·σ)/2 with the Pauli matrices. Then |u*v|²=(1+r(u)·r(v))/2. The"
                    + " two lifted spans from L(w)=(r(w), sqrt(2 sqrt(2)) w_R) in R³⊕R⁴ are orthogonal exactly when"
                    + " the cross equation holds. Centering and tightness imply the lift sums are zero.")),
                Paragraph(Text(
                    "Introduce X(w)=(sqrt(2)w,1)/sqrt(3) in C³ with anchor e=(0,0,1). For a centered tight family"
                    + " of N labels, sum X(w)X(w)*=(N/3)I₃. There is an invertible real linear correspondence between"
                    + " L(w) and X(w)X(w)*−I₃/3 on the seven-dimensional space of traceless Hermitian matrices with"
                    + " (3,3)=0. The projectors have span dimension one greater than the lifted span because their"
                    + " average is I₃/3.")),
                Paragraph(Text(
                    "If an X-ray has multiplicity m, its coefficient α=3m/N in the identity decomposition is at"
                    + " most 1, by testing on the unit ray. For N=5, the five rays are distinct. X(w)'s fixed final"
                    + " coordinate makes equality of rays equivalent to equality of w.")),
                Paragraph(Text(
                    "Consider any centered tight unit X family of the preceding kind whose real projector span has"
                    + " dimension at most four. Choose three linearly independent representatives and apply an"
                    + " invertible complex congruence sending them to the coordinate axes. The resulting off-diagonal"
                    + " parts span at most a real line, because the three coordinate projectors span all diagonals.")),
                Paragraph(Text(
                    "If this line is zero, there are three coordinate rays. Otherwise choose a representative g"
                    + " with nonzero off-diagonal part. If g has three nonzero coordinates, each other non-diagonal"
                    + " representative h has h_i conj(h_j)=λ g_i conj(g_j) for all i≠j with the same λ real and"
                    + " nonzero. The ratios h_i/g_i are then all equal, so there are exactly four rays. If g has two"
                    + " nonzero coordinates, all non-axis rays belong to that coordinate plane, and the remaining axis"
                    + " is the only opposing ray. After undoing the congruence, the plane and line are orthogonal"
                    + " because testing the tightness identity on a unit vector perpendicular to the plane puts that"
                    + " vector on the line. The line therefore has total multiplicity N/3. The three-axis case also"
                    + " has such a line, by the same argument.")),
                Paragraph(Text(
                    "For N=5, any projector span of dimension at most four would give at most four rays or a line"
                    + " of multiplicity 5/3. Therefore the five-side lift spans exactly four dimensions, with the"
                    + " upper bound from its zero sum. The opposing lift has dimension at most three by orthogonality."
                    + " When 3 does not divide c, its projectors consequently have exactly four rays with"
                    + " multiplicities 1≤m_i≤floor(c/3). For c=14 the partitions are (4,4,3,3) and (4,4,4,2).")),
                Paragraph(Text(
                    "Let A have columns sqrt(α_i) X(v_i), with α_i=3m_i/14. Then AA*=I₃, and A* identifies C³"
                    + " unitarily with K=t-perp in C⁴, where t is a unit kernel vector of A. Rephasing the four"
                    + " columns makes t_i=sqrt(1−α_i)>0. In K, a unit ray is unbiased to all four X(v_i) precisely"
                    + " when its coordinates are z_i=sqrt(α_i/3) p_i with |p_i|=1 and sum sqrt(α_i(1−α_i)) p_i=0. The"
                    + " anchor e itself is unbiased, since each X(v_i) has squared anchor component 1/3.")),
                Paragraph(Text(
                    "For each u_i use Y_i=(u_i,1)/sqrt(2), which is unbiased to all X(v_j) exactly when the"
                    + " original cross equation holds, because |X(v_j)*Y_i|²=|1+sqrt(2)v_j*u_i|²/6. Moreover"
                    + " |e*Y_i|²=1/2, and the gauge e*Y_i=1/sqrt(2) makes projector equality equivalent to equality of"
                    + " u_i. After any unitary change of basis the u_i lie in e-perp, and Y_i=(e+u_i)/sqrt(2) with the"
                    + " same centering and tightness.")),
                Paragraph(Text(
                    "In K separate pair-symmetric and pair-antisymmetric coordinates for the pairs of equal"
                    + " weights. The pair-symmetric direction orthogonal to t is a unit vector h. It has squared"
                    + " first-pair symmetric weight k=(1−α_3)/[(1−α_1)+(1−α_3)]=5/7. Put β=2α_1/3=4/7. In an"
                    + " orthonormal basis h, f_A, f_B (the antisymmetric basis vectors multiplied by i), an unbiased"
                    + " point with nonzero h-coordinate has a real representative (x,z_A,z_B). Indeed, making x real"
                    + " makes each pair sum real, and equal magnitudes of its two entries make their difference pure"
                    + " imaginary. In either branch the squared magnitudes satisfy |z_A|²+k|x|²=β and"
                    + " |z_B|²+(1−k)|x|²=1−β.")),
                Paragraph(Text(
                    "First suppose the anchor's h-coordinate is nonzero. Choose its real representative and signs"
                    + " so e=(sqrt(ξ),sqrt(A),sqrt(B)), where A=(4−5ξ)/7 and B=(3−2ξ)/7. Every Y with nonzero"
                    + " h-coordinate is real in its prescribed gauge. Among unbiased Y with h-coordinate zero, the"
                    + " squared magnitudes in the two coordinates are β and 1−β. If both anchor entries there are"
                    + " nonzero, the fixed real overlap e*Y=1/sqrt(2) gives at most two such vectors, which are"
                    + " conjugate. A nonreal vector in this plane implies ξ<1/2 by strict Cauchy–Schwarz, so both A"
                    + " and B are positive whenever this issue arises.")),
                Paragraph(Text(
                    "If all five u are real, they are five unit vectors on the real circle in e-perp with first and"
                    + " second power sums zero by centering and tightness. For their unit complex circle coordinates,"
                    + " the elementary coefficients of degrees 1 and 2 vanish and the self-inversive identities force"
                    + " degrees 4 and 3 to vanish. They are a regular pentagon. Against any fixed v a trigonometric"
                    + " polynomial of degree at most two vanishes on these five distinct points, hence vanishes"
                    + " everywhere. Its first harmonics give Re v=0 and the second harmonics would give (Im v)(Im"
                    + " v)^T=I₂/2, impossible.")),
                Paragraph(Text(
                    "Otherwise the nonreal points must be a conjugate pair by the vanishing imaginary part of the"
                    + " sum. Write e-perp real basis g=(h−sqrt(ξ)e)/sqrt(1−ξ) and f=(0,−sqrt(B),sqrt(A))/sqrt(1−ξ). A"
                    + " conjugate pair must have u=t₀g+(r±i s₀)f with t₀=−sqrt(ξ/(1−ξ)), s₀²=1−t₀²−r². The remaining"
                    + " three are distinct real points of the circle.")),
                Paragraph(Text(
                    "Put D=diag(5/7,1,0) in the h,f_A,f_B basis. An unbiased real Y has Y^T D Y=β, and hence each"
                    + " real u has 2e^TDu+u^TDu−β=0. Set l=e^TDg=−t₀/7, m=e^TDf=−sqrt(AB/(1−ξ)), n=g^TDf=t₀m, and"
                    + " d=g^TDg−β=(2ξ−1)/(7(ξ−1)). The trace of D on e-perp is 2β. The circle coordinates z of the"
                    + " three real u are roots of (d−in)z⁴+2(l−im)z³+2(l+im)z+(d+in)=0. Its leading coefficient is"
                    + " nonzero since n≠0. For w=t₀+ir, their power sums are −2w and −2(w²−s₀²), by the first and"
                    + " second moments of the full frame. Their second elementary symmetric function is 3w²−s₀². The"
                    + " coefficient of z² in the quartic is zero. Eliminating the fourth root using the coefficient of"
                    + " z³ gives (w²+s₀²)(d−in)−4w(l−im)=0.")),
                Paragraph(Text(
                    "From |Y_A|²=β for the conjugate pair one obtains R=rm=(4ξ²−3ξ+1)/(14(1−ξ)). Indeed |Y_A|² is"
                    + " one half of A/(1−ξ)²+B(1−t₀²)/(1−ξ)−2sqrt(AB)r/(1−ξ)^(3/2). Write M=m²=AB/(1−ξ), T=t₀². The"
                    + " imaginary part of the quartic identity divided by t₀m is 2(R/M)d−(T−R²/M+s₀²)−4(−R/(7M)−1)."
                    + " Substitution reduces it to (1−ξ)(16ξ²−84ξ+79)/(2(2ξ−3)(5ξ−4)), strictly positive on 0<ξ<1/2."
                    + " This excludes a nonreal pair when the anchor has nonzero h-coordinate.")),
                Paragraph(Text(
                    "Now suppose the anchor has h-coordinate zero. Swapping both equal-weight pairs defines an"
                    + " involution of K, and the negative of this involution fixes the anchor, negates h, and acts as"
                    + " the identity on the pair-antisymmetric directions. It swaps the two V rays in each pair, and"
                    + " fixes their common final anchor gauge. In the qubit basis diagonalizing the involution the"
                    + " four v are (a,±b),(c,±d). Centering and tightness with pair weights 4 and 3 give, after a"
                    + " phase choice, a=sqrt(3/8), c=−sqrt(2/3), and b,d≠0. Write S=a+c≠0.")),
                Paragraph(Text(
                    "For any compatible unit u=(x,y), the even equation is |x|²+Re(x)/(sqrt(2)S)−1/2=0, the circle"
                    + " of center C₀=−1/(2sqrt(2)S). The odd equations are"
                    + " Re[(sqrt(2)+2ax)conj(y)b]=Re[(sqrt(2)+2cx)conj(y)d]=0. For y≠0 these require real linear"
                    + " dependence of the two coefficients multiplying conj(y). By a Möbius transformation this"
                    + " condition is a generalized circle through the two real points r₁=sqrt(2)c and r₂=sqrt(2)a."
                    + " This follows as well by setting the imaginary part of the product of the first coefficient and"
                    + " the conjugate of the second to zero. The generalized circle cannot be the even circle because"
                    + " the latter has constant term −1/2 while a circle through r₁,r₂ has constant term r₁r₂=−1. At"
                    + " each allowed x at least one odd coefficient is nonzero because their zeros are distinct, so"
                    + " there are exactly two opposite y for every allowed x with y≠0.")),
                Paragraph(Text(
                    "There are at most two nonfixed x values. Using sum y=0 and sum conj(x)y=0, the sums of y at"
                    + " each distinct nonfixed x separately vanish. Thus both reflected vectors must be present at"
                    + " each such x, since the five u are distinct. There are at most two compatible points with y=0,"
                    + " since such x=ζ must have modulus one and Re ζ=−S/sqrt(2). Five points must therefore consist"
                    + " of one fixed ζ and two pairs with x-values x₁,x₂. Centering gives midpoint M₀=(x₁+x₂)/2=−ζ/4,"
                    + " which is nonreal.")),
                Paragraph(Text(
                    "The generalized circle through r₁,r₂ cannot be the real line since M₀ is nonreal. Let C be its"
                    + " center. Its real part is S/sqrt(2). Both C and C₀ lie on the perpendicular bisector of x₁,x₂,"
                    + " so C−C₀ is a positive multiple of M₀−C₀, as can be seen from the real-coordinate ratio"
                    + " (4S²+2)/(S²+2). Taking the difference of the circle equations at x₁ and x₂ and averaging gives"
                    + " 2(C−C₀)·M₀=−1/2, where the dot is the real planar dot product. However (M₀−C₀)·M₀=1/8. This is"
                    + " the desired contradiction.")),
                Paragraph(Text(
                    "Here α=(6/7,6/7,6/7,3/7), so the kernel phase equation has the ratio sqrt(2) between the"
                    + " fourth and any of the first three coefficients. Each unbiased ray has a unique representative"
                    + " with p₄=1 and p₁+p₂+p₃=−sqrt(2), where all phases have modulus one. Let E be the anchor triple"
                    + " and P a candidate triple. Their normalized overlap is [1+2 sum conj(E_i)P_i]/7. Thus"
                    + " compatible rays are the zeros of F_E(P)=|1+2 sum conj(E_i)P_i|²−49/2 on this phase curve.")),
                Paragraph(Text(
                    "The integer interval verifier in the linked request bounds the number of distinct zeros by"
                    + " four for every anchor on the entire phase curve. Parametrize each chart by x=Re P₁ in"
                    + " [−1,1/(2sqrt(2))] and choose the sign of Im P₁ and the sign of the difference P₂−P₃. With"
                    + " S=−sqrt(2)−P₁ the remaining entries are [S±iS sqrt(4−|S|²)/|S|]/2. Since |S| is positive, this"
                    + " covers all triples. The four charts concatenate cyclically. Starting with positive sine and"
                    + " positive difference branch and increasing x, follow with positive sine and negative branch"
                    + " decreasing x, then negative sine and negative branch increasing x, then negative sine and"
                    + " positive branch decreasing x. At the outer x endpoint the difference vanishes, and at x=−1 the"
                    + " sine vanishes. Conjugation covers negative-sine anchors.")),
                Paragraph(Text(
                    "The phase curve is a smooth circle because the differential of the complex sum has real rank"
                    + " two everywhere. A rank drop would require all three phases collinear, making the modulus of"
                    + " the sum 1 or 3. In angle coordinates a smooth everywhere nonzero tangent is"
                    + " μ_j=Im(conj(P_{j+1}) P_{j+2}), with indices cyclic. Along this tangent"
                    + " μ_j'=(μ_{j+2}−μ_{j+1})Re(conj(P_{j+1}) P_{j+2}). If H=1+2 sum conj(E_i)P_i, then H'=2i sum μ_j"
                    + " conj(E_j)P_j and H''=2 sum (i μ_j'−μ_j²)conj(E_j)P_j. These identities supply the first and"
                    + " second derivative enclosures used in the check.")),
                Paragraph(Text(
                    "The checker uses outward integer fixed-point intervals for all arithmetic, including square"
                    + " roots via integer square root. It covers each anchor chart by dyadic intervals. For each"
                    + " anchor interval it discards closed point cells on which F_E excludes zero and joins"
                    + " consecutive remaining cells in the cyclic chart order. Each joined arc has at most one zero if"
                    + " every cell excludes zero for the first derivative. It has at most two if every cell excludes"
                    + " zero for the second derivative. The continuous derivatives have constant sign along the"
                    + " corresponding connected arc for each fixed E, so both rules follow from Rolle's theorem. A"
                    + " discarded cell breaks the circle, and every endpoint is covered by at least one closed cell."
                    + " The executable check subdivides anchor intervals until it proves a sum of arc bounds at most"
                    + " four. It finished successfully with 98 anchor intervals visited, maximum subdivision depth 7,"
                    + " and verified upper bound 4. Thus five distinct Y rays cannot exist.")),
                Paragraph(Text(
                    "Use the real equilateral unit triangle T in C², with angles 0, 2π/3, 4π/3. A unit vector (z,w)"
                    + " is compatible with all three vertices if |z|²+sqrt(2)Re z=1/2 and Re[(conj(z)−sqrt(2))w]=0."
                    + " These conditions follow by expanding the cross expression and using cos(2θ)=cos θ,"
                    + " sin(2θ)=−sin θ on the three angles.")),
                Paragraph(Text(
                    "Choose a unit ζ with Re ζ=−1/(2sqrt(2)). The circle |z+1/sqrt(2)|=1 contains ζ and has the"
                    + " point M=−ζ/4 strictly inside. Pick endpoints z₁,z₂ of a chord through M with that midpoint."
                    + " Then z₁+z₂=−ζ/2, and the circle equations give |z₁|²+|z₂|²=3/4. For each j choose w_j of"
                    + " modulus sqrt(1−|z_j|²) perpendicular in the stated real-linear sense. The five vectors"
                    + " (ζ,0),(z₁,±w₁),(z₂,±w₂) are centered unit vectors. Their frame operator is diagonal with first"
                    + " diagonal entry 1+2(3/4)=5/2, so it is 5I/2. Their cross condition holds with T. Repeating each"
                    + " triangle vertex c/3 times gives the opposing c-frame whenever 3 divides c.")),
                Paragraph(Text(
                    "When the second side has a number of rank-one effects indivisible by three, feasibility with"
                    + " five on the first side reduces to four distinct opposing rays. The exclusion here uses the"
                    + " specific multiplicities forced when c=14. General four-ray multiplicities and general interior"
                    + " profiles remain open.")))),
            new DocumentBlock.Section(H("Nonuniform symmetric four-vector qutrit lower boundary"), Blocks(
                Paragraph(Text(
                    "The lower-boundary profile (35,7)/(28,6) is attainable with τ=1/490. "
                    + "Its divided profile (5,1)/(14,3) has the same rank fractions and is excluded above. "
                    + "Thus count replication has no general converse.")),
                Paragraph(Text(
                    "Fix t=1/6, ρ=sqrt(35/37), y=ρ(−1/6+i), and z=(35+12i)/37. "
                    + "Use u=(i,0),(−i,0),(it,y),(it,−y) with multiplicities (7,10,9,9). "
                    + "Use v=(1,±1)/sqrt(2),(−1,±z)/sqrt(2) with multiplicity seven each. "
                    + "The weighted sums vanish and the frame operators are (35/2)I₂ and 14I₂. "
                    + "All overlaps w=u*v satisfy |w|²+sqrt(2)Re w=1/2. "
                    + "Lift to X=(sqrt(10/17)u,sqrt(7/17)), Y=(sqrt(7/12)v,sqrt(5/12)). "
                    + "The positive third coordinate fixes the phase of each raw vector.")),
                Paragraph(Text(
                    "The rank-one effects are (17/245)XX* and (3/35)YY*. Their sums are "
                    + "diag(5/7,5/7,1) and diag(7/10,7/10,1). For P=diag(1,1,0), seven copies of "
                    + "(2/49)P and six copies of (1/20)P complete the respective POVMs. "
                    + "Since |X*Y|²=35/102, the three scalar Gram blocks all equal 1/490. "
                    + "The rank-two overlap block is I₂/sqrt(490).")),
                Paragraph(Text(
                    "For this anchored support with 0<t<1/2, use y=sqrt((1−t²)/(1+t²))(−t+i) "
                    + "and z=(1+it)²/(1+t²). The only compatible unit vectors are the four displayed v. "
                    + "Centering forces common multiplicity ℓ there. The first support requires "
                    + "t=s/(2r) for coprime integers r>s>0 and multiplicities "
                    + "N(2r²−s²−rs)/2, N(2r²−s²+rs)/2, Nr², Nr², with N>0 integral. "
                    + "N must be even when r is even and s is odd and is unrestricted otherwise. "
                    + "For a=N(4r²−s²), c=4ℓ, and b>0 with a>2b, the boundary requires the positive "
                    + "integer d=2ℓ(a−2b)/(a+2b). The frame lift gives sufficiency on this support.")),
                Paragraph(Text(
                    "The full derivation is in Library/Divergence/shaarinasirmancini2026block.md. "
                    + "Shaari, Nasir and Mancini give the block criterion in Definition 10 and Corollary 14 "
                    + "of arXiv:2612.01263v1. Section V asks the rank-profile question. "
                    + "General four-support multiplicities with five first-side rank-one labels and "
                    + "the general strict-interior classification remain open.")))))));
}

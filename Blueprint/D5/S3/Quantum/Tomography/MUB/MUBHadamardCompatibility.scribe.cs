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
                    + "realizes all these choices in dimension two.")))))));
}

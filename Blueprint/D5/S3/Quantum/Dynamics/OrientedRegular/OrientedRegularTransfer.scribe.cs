using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.OrientedRegular;

internal sealed class OrientedRegularTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer.";
    private static readonly LibraryNoteRef Song =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connected oriented realizations with return phase +1 admit connected regular realizations with the same complete normalized transfer times.",
        H("Complete transfer times in regular oriented graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exponential-kronecker-sum"),
                DeclarationHandle.Create(Prefix + "exp_kronecker_sum"),
                H("Exponential of a Kronecker sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(Paragraph(Text("The two tensor lifts A ⊗ I and I ⊗ B commute. Their continuous matrix ring homomorphisms carry exponentials to the lifted exponentials, whose product is exp(A) ⊗ exp(B)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exponential-intertwining"),
                DeclarationHandle.Create(Prefix + "exp_intertwines"),
                H("The exponential preserves an intertwining relation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(Paragraph(Text("If AQ = QB for square complex matrices A and B and a rectangular matrix Q, then each power of A intertwines with the corresponding power of B through Q. Continuity of the two multiplication maps gives exp(A)Q = Q exp(B) by the exponential series."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("regular-oriented-time-realization"),
                DeclarationHandle.Create(Prefix + "regularize_oriented_time_realization"),
                H("Exact regularization of a complete transfer class"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(
                    Paragraph(Text("Write H = iA and U(t) = exp(tA). A modulus-one entry occupies the entire source column because U(t) is unitary. Since U(t) commutes with H², a transfer from a to b gives (H²)ₐₐ = (H²)ᵦᵦ. Each of these diagonal entries equals the degree of the corresponding vertex. The degree d is positive for a connected graph with a least positive line return.")),
                    Paragraph(Text("Song's Theorem 4.2 uses Cartesian powering to make the marked diagonal copies independent. Here put B = A ⊗ I + I ⊗ A. The equal-class degree argument gives each marked diagonal copy degree 2d. Choose r = 2|V|. Song's Lemma 4.1 supplies the singleton-cell lift and normalized intertwining inclusion, specialized here to singleton marked cells and cells of size r² elsewhere. The additional paired-cancellation construction attaches signed gadgets at pairs of equal inclusion rows, extends the inclusion by zero rows, and completes every vertex to degree 2dr² while preserving connectivity and the intertwiner.")),
                    Paragraph(Text("The amplitude powering and off-target bound follow the argument of Song's Theorem 4.2. For a source and destination in the marked class the new amplitude at time t is the square of the old amplitude at time rt. All other entries of that source column have modulus at most 1/r, with zero entries on the new attachments. Thus all real times with transfer, including return times, correspond by multiplication by r. If the original least positive line return is T, the new one is T/r and its return phase is +1. The equality t/(T/r) = rt/T gives equality of the full normalized images in ℝ/ℤ, including irrational classes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("song-regular-oriented-sufficiency"),
                DeclarationHandle.Create(Prefix + "song_regular_oriented_realization"),
                H("Song's admissible sets in regular oriented graphs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Song),
                Blocks(
                    Paragraph(Text("Let Λ be a finite subset of ℝ/ℤ containing zero, with rational cosines of every pairwise difference multiplied by 2π. Song's Theorem 1.1 (iv) → (ii) supplies a connected unweighted oriented realization with least positive vertex period and return phase +1. The Lean theorem takes this implication as a premise and regularizes its realization.")),
                    Paragraph(Text("For necessity, the published implication (i) → (iv) applies to connected unweighted regular mixed graphs by viewing them as connected unweighted mixed graphs. The two implications give the regular mixed graph classification asked for in Question 4."))),
                DescribeRole.Theorem)),
        []));
}

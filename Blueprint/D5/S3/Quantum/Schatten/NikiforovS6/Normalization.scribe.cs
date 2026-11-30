using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class NormalizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Normalization";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A normalized principal core", H("A normalized principal core"), Blocks(
            Describe.Lean(DescribeId.Create("normalization-normalize-at-positive-diagonal"),
                DeclarationHandle.Create(Module + ".normalize_at_positive_diagonal"), H("normalize_at_positive_diagonal"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Simultaneous row and column sign changes make the selected positive diagonal row all ones."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalization-normalized-principal-core"),
                DeclarationHandle.Create(Module + ".normalized_principal_core"), H("normalized_principal_core"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A flat rank-six sign matrix of trace zero can be relabelled and normalized with an invertible principal core containing the first index."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalization-positive-diagonal-of-trace-zero"),
                DeclarationHandle.Create(Module + ".positive_diagonal_of_trace_zero"), H("positive_diagonal_of_trace_zero"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A nonempty sign matrix of trace zero has a positive diagonal entry. All negative diagonal entries would give trace equal to the negative order."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalization-relabel-schur"),
                DeclarationHandle.Create(Module + ".relabel_schur"), H("relabel_schur"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Permuting the selected core indices and corresponding full columns preserves the Schur reconstruction."))), DescribeRole.Theorem))));
}

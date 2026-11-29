using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class CompressionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Compression";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Row-type frequencies of a flat sign matrix", H("Row-type frequencies of a flat sign matrix"), Blocks(
            Describe.Lean(DescribeId.Create("compression-gram-eq-weighted-types"),
                DeclarationHandle.Create(Module + ".gram_eq_weighted_types"), H("gram_eq_weighted_types"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Grouping the normalized principal columns by their row types gives the weighted Gram matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("compression-frequency-le-of-projection"),
                DeclarationHandle.Create(Module + ".frequency_le_of_projection"), H("frequency_le_of_projection"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Each type carries at most one sixth of the total mass under the flat rank-six projection."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("compression-half-mass-of-trace-zero"),
                DeclarationHandle.Create(Module + ".half_mass_of_trace_zero"), H("half_mass_of_trace_zero"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Trace zero divides the frequencies equally between the positive and negative diagonal classes."))), DescribeRole.Theorem))));
}

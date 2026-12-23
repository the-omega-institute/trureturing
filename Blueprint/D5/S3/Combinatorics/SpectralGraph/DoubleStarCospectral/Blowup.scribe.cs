using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral;

internal sealed class BlowupDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/AdjacencyProduct/barrancabarrus2025doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact spectral constraints",
        H("Exact spectral constraints"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "trace_pow_quotient"),
                H("Trace reduction to the weighted quotient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each positive power, the real adjacency trace of a finite blow-up equals that of its six-class quotient matrix weighted by vertex class sizes. Factor the adjacency matrix through the class indicators and commute the rectangular factors around the trace."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "quotient_trace_four"),
                H("Fourth spectral moment of the templates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each of the four templates the trace of the fourth quotient power equals twice the square of the edge mass minus four times the minor mass. For a five-vertex path the minor mass is the product of the second and fourth weights times the sum of the three products of pairs of the first, third and fifth weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-3"),
                DeclarationHandle.Create(Prefix + "representation_of_cospectral"),
                H("Cospectral graphs are template blow-ups"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every graph on forty vertices cospectral with the four-leaf and thirty-four-leaf double star is represented by a blow-up of one of the four templates. All active classes occur and other vertices can only be isolated."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-4"),
                DeclarationHandle.Create(Prefix + "mass_invariants"),
                H("Exact spectral constraints"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every such cospectral blow-up has edge mass thirty-nine and minor mass one hundred thirty-six, from traces seventy-eight and two thousand four hundred ninety-eight at powers two and four."))), DescribeRole.Theorem))));
}

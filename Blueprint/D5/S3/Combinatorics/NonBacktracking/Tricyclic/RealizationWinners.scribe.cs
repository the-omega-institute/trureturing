using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class RealizationWinnersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationWinners.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The largeGraph and smallGraph definitions use the admissible optimal tuples to construct actual simple subdivisions.",
        H("Attaining graphs"),
        Blocks(
            Describe.Lean(DescribeId.Create("large-graph"),
                DeclarationHandle.Create(Prefix + "largeGraph"), H("Large-order winner"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The canonical balanced hub subdivision exists for total edge length at least twelve."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("small-graph"),
                DeclarationHandle.Create(Prefix + "smallGraph"), H("Small-order winners"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The six listed tuples define actual simple graphs."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("large-graph-spec"),
                DeclarationHandle.Create(Prefix + "large_graph_spec"), H("Large-order attainment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every m≥12, the constructed graph is connected, has minimum degree at least two, m−2 vertices and m edges, and attains the sharp hub value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-graph-spec"),
                DeclarationHandle.Create(Prefix + "small_graph_spec"), H("Small-order attainment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every index zero through five, the constructed graph has the required connectedness, minimum degree, vertex count, edge count and sharp metric."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-graph-values"),
                DeclarationHandle.Create(Prefix + "small_graph_values"), H("Exact small-order metric"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The respective actual graph values are 133/12, 2741/210, 769/48, 302/15, 1151/50 and 611/22."))), DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring;

internal sealed class NormalizedMarginDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked shortest-distance rows, scaled score rows and degree comparisons give the strict inequality without a candidate guard.",
        H("Strict margins from compact geodesic certificates"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Scoring/CompactBfs.bfsCheck_sound"),
                H("Shortest-distance witness soundness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The row checks force the distance and shortest-walk multiplicity entries to equal the indexed geodesic table."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "Scoring/CompactScores.scaledScores_exact"),
                H("Exact scores with a positive scale"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The checked score integers are the rational native scores multiplied by a common positive scale."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create(Dir + "Scoring/NormalizedMargin.strict_of_compact"),
                H("Strict count inequality from the compact certificate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The adjacency witness agrees with the graph and the checked distance and score witnesses fix the native degree and betweenness comparisons. Positivity of the scale preserves their strict order. A true margin check therefore establishes the strict native pair-count inequality."))),
                DescribeRole.Theorem))));
}

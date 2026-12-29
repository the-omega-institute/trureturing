using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring;

internal sealed class MostafaFastCertificateDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite score check computes the same strict inequality as the native betweenness definition.",
        H("Exact finite graph score computation"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Scoring/MostafaFastGeodesics.fastScore_eq_betweenness"),
                H("Geodesic table scores"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The adjacency-matrix powers count walks at each length. The first nonempty walk layer provides the graph distance and shortest-walk count. The product of the counts from each endpoint to an intermediate vertex counts the shortest walks passing internally through that vertex when the distances add correctly. The resulting normalized sum equals native betweenness."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "Scoring/MostafaFastCertificate.fastCheckCode_sound"),
                H("Sound strict score check"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For a subdivision code satisfying the candidate predicate, a successful fast score check implies that four times its discordant count is strictly less than its vertex count minus six times its concordant count."))),
                DescribeRole.Theorem))));
}

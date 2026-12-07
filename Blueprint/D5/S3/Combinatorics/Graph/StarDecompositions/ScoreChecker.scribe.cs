using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class ScoreCheckerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/ScoreChecker.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checking orientation scores.", H("Checking orientation scores"), Blocks(
            Describe.Lean(DescribeId.Create("star-score-checker-1"),
                DeclarationHandle.Create(Prefix + "checkScores"),
                H("Score certificate checker"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rows list one score for each vertex, with one row per part. The checker verifies allowed scores, the edge-count total, and sorted-prefix bounds for every choice of how many vertices are selected from each part."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("star-score-checker-2"),
                DeclarationHandle.Create(Prefix + "checkScores_sound"),
                H("Induced-set inequalities from sorted prefixes"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For fixed selected counts per part, choosing the smallest scores minimizes the sum over selected vertices. All choices of those counts have the same induced edge count. A successful checker therefore gives the Hall inequalities for every actual vertex selection."))),
                DescribeRole.Theorem))));
}

using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores;

internal sealed class MostafaOrbitScoresK6Document : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered six-core score keys agree up to permutation with the packed coverage list of 125 representatives.",
        H("Ordered six-core score representatives"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Scoring/ScorePredicate.scoresOn_perm"),
                H("Score obligations under permutation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Permuting a key list preserves its strict score obligations. The endpoint checks the six-core permutation and applies the theorem to transport the ordered certificate rows to the packed representative keys. The endpoint proof checks each row using compact adjacency, geodesic and scaled score data and consumes the transported inequalities."))),
                DescribeRole.Theorem))));
}

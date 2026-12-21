using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores;

internal sealed class FourCorePrefixDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered four-core keys agree up to permutation with the packed coverage list. The endpoint proof replays the score checks for the first six hundred keys and the remaining suffix.",
        H("Ordered four-core score representatives"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Scoring/ScorePredicate.scoresOn_perm"),
                H("Score obligations under permutation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Permuting a key list preserves its strict score obligations. The endpoint applies this theorem after checking the alignment of the 1815 ordered four-core keys with the packed coverage keys."))),
                DescribeRole.Theorem))));
}

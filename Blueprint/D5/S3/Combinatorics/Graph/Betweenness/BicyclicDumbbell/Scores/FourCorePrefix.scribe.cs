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
                DeclarationHandle.Create(Dir + "Scores/MostafaK4ExportAxis.exportedKeys4_perm_packedInputKeys4"),
                H("Ordered four-core key axis"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The explicit ordered list of 1815 keys is a permutation of the packed representative keys used in the coverage theorem."))),
                DescribeRole.Theorem))));
}

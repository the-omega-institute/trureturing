using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits;

internal sealed class MostafaOrbitUseDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ordered five-core representative list contains 150 original representatives. Each representative is checked with its native score witness and threshold, and the blocks concatenate to the complete strict score certificate.",
        H("Five-core strict score certificate"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Scores/Orbit5Full.fiveCoreScores"),
                H("Complete five-core certificate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("The certificate retains the original ordering of explicitOrbitKeys5, the actual score vectors and thresholds in the eleven consecutive blocks, and the strict inequality 4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c for every connected decoded representative."))),
                DescribeRole.Theorem))));
}

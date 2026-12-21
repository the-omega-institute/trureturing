using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores;

internal sealed class MostafaOrbitScoresK6Document : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict score inequality holds for the connected decodings of the 125 keys in the six-core packed representative list.",
        H("Strict score certificates for core order 6"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Scores/MostafaOrbitScoresK6.packed_scores6"),
                H("Complete strict score list"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Each representative carries an explicit adjacency list, all-pairs shortest-distance and multiplicity witnesses, and scaled betweenness scores. The verified adjacency and score checks imply the strict pair-count inequality for the decoded graph. The checked list partition covers the specified representative keys exactly."))),
                DescribeRole.Theorem))));
}

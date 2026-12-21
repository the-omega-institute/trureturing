using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores;

internal sealed class Orbit3FullDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict score inequality holds for the connected decodings of the 363 keys in the tail of the three-core orbit key list.",
        H("Strict score certificates for core order 3"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Scores/Orbit3Full.scores3"),
                H("Complete strict score list"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Each representative carries an explicit adjacency list, all-pairs shortest-distance and multiplicity witnesses, and scaled betweenness scores. The verified adjacency and score checks imply the strict pair-count inequality for the decoded graph. The checked list partition covers the specified representative keys exactly."))),
                DescribeRole.Theorem))));
}

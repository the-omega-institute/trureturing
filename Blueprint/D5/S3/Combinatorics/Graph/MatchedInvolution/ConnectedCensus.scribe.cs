using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class ConnectedCensusDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked insertion and relabeling cover every simple graph at a specified edge count.",
        H("Connected census"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-connectedcensus-checklevel-sound"),
                DeclarationHandle.Create(Prefix + "checkLevel_sound"),
                H("Check level sound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If the finite insertion checker accepts its rows, every permitted new unordered edge of every preceding representative reaches a listed next representative by a permutation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedcensus-relabel-covered"),
                DeclarationHandle.Create(Prefix + "relabel_covered"),
                H("Relabel covered"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Starting from the empty edge list, the level coverage relation gives a relabeling to a representative at every checked edge count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedcensus-graph-covered"),
                DeclarationHandle.Create(Prefix + "graph_covered"),
                H("Graph covered"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A simple graph on the fixed finite carrier with the specified edge count is isomorphic to a graph represented by the corresponding level."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedcensus-edgecount-eq"),
                DeclarationHandle.Create(Prefix + "edgeCount_eq"),
                H("Edge count eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The computed count of distinct unordered edges is the cardinality of the graph's edge set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-connectedcensus-levelcovers"),
                DeclarationHandle.Create(Prefix + "LevelCovers"),
                H("Level covers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each preceding representative and each absent edge, some next representative is its relabeling after insertion."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-connectedcensus-checklevel"),
                DeclarationHandle.Create(Prefix + "checkLevel"),
                H("Check level"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Check the finite table supplying a relabeling for each required insertion."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-connectedcensus-graphrelabel"),
                DeclarationHandle.Create(Prefix + "graphRelabel"),
                H("Graph relabel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An isomorphism from a graph to the graph represented by a relabelled edge list."))), DescribeRole.Definition)),
        []));
}

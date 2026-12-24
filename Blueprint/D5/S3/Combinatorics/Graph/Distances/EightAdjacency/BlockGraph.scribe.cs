using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.EightAdjacency;

internal sealed class BlockGraphDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/EightAdjacency/BlockGraph.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graphs from six-point transversal blocks.",
        H("Graphs from six-point transversal blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eight-adjacency-block-graph"),
                DeclarationHandle.Create(Owner + "exists_block_graph"),
                H("Tight apex pairs force the full join"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take a nonempty finite set of copies of the residues modulo 67. Suppose six-point blocks cover all "
                    + "old points, meet each copy at most once, and intersect in at most two points for distinct labels. "
                    + "There is a simple graph on the old points and block labels whose eight-adjacency dimension is at "
                    + "most the old point count. Its one-vertex join is feasible and has dimension equal to its order. "
                    + "Inside each copy the seven closed nonneighbors are a translate of zero and the signed residues "
                    + "one, four, and sixteen. Distinct such translates meet in at most two points. "
                    + "A block vertex has precisely its six block points as old nonneighbors. The pair formed by the apex "
                    + "and a block vertex forces the apex, that vertex, and the six points into every join generator."))),
                DescribeRole.Theorem)),
        []));
}

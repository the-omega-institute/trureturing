using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class FourPathGeometryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/FourPathGeometry.";

    private static DocumentBlock Result(string selector, string heading, string prose) =>
        Describe.Lean(
            DescribeId.Create("theta-spn-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + selector),
            H(heading),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-path geometry for SPN graphs.",
        H("Edge count and graph transport"),
        Blocks(
            Paragraph(Text("The graph consists of four native simple paths with common distinct endpoints. The paths have disjoint edge sets and share only their endpoints. Their vertices and edges exhaust the graph. Every path has positive length and simplicity permits at most one direct hub edge. The SPN predicate quantifies over all real symmetric COP matrices with zero off-diagonal entries at nonedges. Graph edges may carry zero weights. Both summands in the SPN decomposition have unrestricted graph support.")),
            Result("card_edges", "Four-path edge count",
                "The disjoint union of interior path vertex sets and the two hubs gives the vertex count. Summing path lengths over disjoint edge sets gives the edge count, which exceeds the vertex count by two."),
            Result("spn_delete_edge", "Deleting any path edge",
                "Each edge belongs to a cycle formed by its path and a distinct path. Its deletion leaves a connected spanning graph with one more edge than vertices. The cycle-rank-at-most-two theorem supplies SPN for that support.")))));
}

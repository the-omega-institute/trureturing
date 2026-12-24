using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class VertexEdgePathReplacementDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Domination/VertexEdgePathReplacement.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A local replacement on a path in an efficiently dominated simple graph gives a smaller independent vertex-edge dominating set.",
        H("Vertex-edge domination on a degree-two path"),
        Blocks(
            Node("closed-neighborhood", "Closed neighborhood membership", "InClosed", DescribeRole.Definition,
                "A vertex is in the closed neighborhood of a given vertex if it equals that vertex or is adjacent to it."),
            Node("efficient-domination", "Efficient domination", "EfficientDominating", DescribeRole.Definition,
                "Each closed neighborhood contains exactly one vertex of the selected finite set."),
            Node("ve-domination", "Vertex-edge domination", "VEDominating", DescribeRole.Definition,
                "For every edge, the set contains a vertex in the closed neighborhood of at least one endpoint. This is the vertex-edge domination definition in Section 2 of Büyükçolak and Kuenzel's Girth Bounds for Well-ve-Covered Graphs (arXiv:2612.08962v1)."),
            Node("minimal-independent", "Inclusion-minimal independent domination", "MinimalIndependentVE", DescribeRole.Definition,
                "The set is independent and vertex-edge dominating. Every vertex-edge dominating subset of it equals the set itself."),
            Node("well-ve-covered", "Well-ve-covered graphs", "WellVECovered", DescribeRole.Definition,
                "Any two inclusion-minimal independent vertex-edge dominating finite sets have the same cardinality."),
            Node("degree-two-path", "Path with degree-two internal vertices", "IsDegreeTwoPath", DescribeRole.Definition,
                "The path is an injection from the integers 0 through 12 into the vertex type. Consecutive positions are adjacent, and each internal vertex has only its predecessor and successor as neighbors."),
            Node("replacement-set", "The replacement set", "replacement", DescribeRole.Definition,
                "Delete the vertices at positions 3, 6, and 9 from the given set and add the vertices at positions 4 and 8."),
            Node("replacement-coverage", "The replacement is independent and covers every edge", "replacement_independent_ve_dominating", DescribeRole.Theorem,
                "Let D efficiently dominate a simple graph and meet the degree-two path exactly at positions 0, 3, 6, 9, and 12. The replacement is independent and vertex-edge dominating, and its cardinality is the cardinality of D minus one. Any vertex that loses its original witness is on the path. The only potentially uncovered vertices are at positions 2, 6, and 10, and no two of these are adjacent. The added vertices have only consecutive path neighbors, with none selected after the replacement. The path endpoints may have additional neighbors."),
            Node("unequal-minimal-cardinalities", "The graph fails well-ve-coveredness", "not_wellVECovered_of_degreeTwoPath", DescribeRole.Theorem,
                "Under the same path and selection hypotheses, suppose each vertex of D is incident to an edge. Each such edge has its selected endpoint as the unique witness in D by efficient domination at both endpoints, so D is inclusion-minimal. A minimal vertex-edge dominating subset of the replacement inherits independence and is strictly smaller than D.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

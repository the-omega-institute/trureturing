using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class FacetDimensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The retained edge and coordinate supporting faces have affine codimension one.",
        H("Facet dimensions of adjacent block polytopes"),
        Blocks(
            Node("edge", "Retained-edge face dimension", "retained_face_finrank",
                "The strict point on a retained edge lies in a relatively open subset of its supporting hyperplane. Every direction in the kernel of the edge sum admits a small step within this subset. Differences of such points span the kernel, which has codimension one."),
            Node("coordinate", "Coordinate face dimension", "coordinate_face_finrank",
                "Set the selected coordinate to zero and every other coordinate to the same sufficiently small positive value. All edge bounds have strict slack. In the coordinate hyperplane, this point has a relatively open neighborhood in the polytope, so the face has codimension one.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges"))]));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-facet-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}

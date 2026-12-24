using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class CubeStripCompressionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/CubeStripCompression";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            Module,
            "Boundary-relative compression and signed concatenation in the square.",
            "cube-strip-compression",
            []),
        H("Compression in the square"),
        Blocks(
            Node("rectangle-value", "compressRectangle_apply_of_affine",
                "Affine rectangle coordinates",
                "The compressed map evaluates the original square loop at the normalized " +
                "coordinates of every point of the rectangle, including its edges.",
                DescribeRole.Theorem),
            Node("rectangle-boundary", "compressRectangle_eq_base",
                "Value on the exterior and edges",
                "Clamping a coordinate on or beyond an edge sends the point to the square " +
                "boundary, where the loop takes the basepoint value.",
                DescribeRole.Theorem),
            Node("rectangle-homotopy", "rectangleHomotopy", "Homotopy relative to the boundary",
                "Linear interpolation moves each edge from the unit square to the prescribed " +
                "rectangle. Each intermediate width stays positive, and the homotopy fixes " +
                "the entire square boundary.",
                DescribeRole.Definition),
            Node("row-rescaling", "rowScaledRectangleHomotopy",
                "Continuous transverse rescaling",
                "A continuous factor on each row changes the transverse coordinate. " +
                "Interpolating with the unit factor preserves the value on the square boundary.",
                DescribeRole.Definition),
            Node("triangular-comparison", "rowScaledRectangle_apply_triangular",
                "Straightening triangular coordinates",
                "For the coordinate map sending (r, v) to (r, r v), reciprocal row scaling " +
                "makes the endpoint an exact rectangle in (r, v), including the basepoint region.",
                DescribeRole.Theorem),
            Node("disjoint-motions", "disjointMotion",
                "Simultaneous motion on disjoint supports",
                "When at most one piece takes a non-basepoint value at each time and point, " +
                "the moving square maps combine into one homotopy fixing the entire boundary.",
                DescribeRole.Definition),
            Node("strip-classes", "stripSubdivision_class", "Classes of dyadic strip maps",
                "Each subdivision splits the current square into its left and right half-cubes. " +
                "An empty strip contributes the identity. Each patch contributes its original " +
                "loop class or its inverse according to whether its first coordinate is reflected. " +
                "The class of the combined map is their product in left-to-right order.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

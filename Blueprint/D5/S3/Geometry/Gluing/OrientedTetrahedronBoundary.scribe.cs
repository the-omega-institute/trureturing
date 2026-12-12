using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class OrientedTetrahedronBoundaryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(Module, "An explicit chart for the ordered tetrahedron boundary.",
            "oriented-tetrahedron-boundary", []),
        H("The ordered tetrahedron boundary"),
        Blocks(
            Node("chart", "chart", "The boundary chart",
                "Use the ordered triangle as a parameter disk. When its minimum coordinate is at least one sixth, " +
                "double the three coordinates and subtract one third to reach the face opposite vertex zero. " +
                "In the outer region the minimum determines the weight of vertex zero, and the normalized " +
                "residual coordinates determine the point on the rim of the opposite face. The quotient of the " +
                "parameter disk is homeomorphic to the actual simplicial boundary.",
                DescribeRole.Definition),
            Node("chart-base", "chart_base", "The marked vertex",
                "The collapsed square boundary maps to vertex zero in the original ambient coordinates.",
                DescribeRole.Theorem),
            Node("opposite-patch", "chart_oppositePatch", "The positive patch opposite vertex zero",
                "The square patch has coordinates one third plus half the reference coordinates. " +
                "Its image under the whole-boundary chart is precisely the original ordered opposite face.",
                DescribeRole.Theorem),
            Node("opposite-comparison", "oppositeAttachmentHomotopy", "Compression of the opposite face",
                "On this positive patch the actual attaching map deforms to the prescribed compressed " +
                "reference disk while fixing its entire boundary.",
                DescribeRole.Definition),
            Node("charted-pinch", "chartedPinch", "The based four-face pinch",
                "Transport the original pinch to the square quotient using its marked vertex.",
                DescribeRole.Definition),
            Node("chart-compression", "chartedPinchCompression", "Simultaneous compression on the four faces",
                "Each summand compresses in its own square coordinates. The four compressions agree at " +
                "the common basepoint, giving a homotopy of the charted pinch relative to the square rim.",
                DescribeRole.Definition),
            Node("compression-face", "compressedPinch_apply_face", "Evaluation of the compressed pinch",
                "On each original face the endpoint is its rectangle map into the corresponding summand.",
                DescribeRole.Theorem),
            Node("outer-patches", "chart_fanPatch", "Original coordinates on the three outer patches",
                "The radial parameter is the weight of vertex zero. The angular parameter divides " +
                "the remaining weight between the two other vertices in their original order.",
                DescribeRole.Theorem),
            Node("row-motion", "chartedPinchRowHomotopy", "Simultaneous transverse rescaling",
                "All face compressions can rescale their rows at once. The resulting homotopy " +
                "starts at the compressed charted pinch and fixes the full square boundary.",
                DescribeRole.Definition),
            Node("straightened-class", "straightenedPinch_class", "Class of the explicit representative",
                "The original charted pinch and the representative with row-scaled outer compressions " +
                "have equal boundary-relative classes.",
                DescribeRole.Theorem),
            Node("attachment-straightening", "attachmentStraightening", "Straightening the actual attachment",
                "After retaining the surviving faces, the actual attaching map deforms to the same " +
                "representative while fixing the full square boundary.",
                DescribeRole.Definition),
            Node("half-fan-rectangles", "straightenedPinch_apply_halfFan", "Rectangles in the outer half-fans",
                "The representative is the corresponding face loop compressed to [1/4, 1/2] squared " +
                "in each half-fan parameter square.",
                DescribeRole.Theorem),
            Node("opposite-rectangle", "straightenedPinch_apply_opposite", "Rectangle on the opposite patch",
                "The same representative is the compressed reference face loop on the positive opposite patch.",
                DescribeRole.Theorem),
            Node("outer-orientation", "fan_orientation", "Orientation in deletion order",
                "The signed areas in the parameter triangle have signs negative, positive and negative " +
                "on the three outer faces, compared with their ordered barycentric coordinates. " +
                "The affine inner patch has positive sign.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

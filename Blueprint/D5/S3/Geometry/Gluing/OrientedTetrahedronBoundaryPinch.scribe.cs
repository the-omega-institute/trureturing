using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class OrientedTetrahedronBoundaryPinchDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/OrientedTetrahedronBoundaryPinch";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(Module, "Simultaneous compression and straightening of the four-face pinch.",
            "oriented-tetrahedron-boundary-pinch", []),
        H("Straightening the ordered tetrahedron pinch"),
        Blocks(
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
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

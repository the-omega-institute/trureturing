using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class TetrahedronFacePinchDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/TetrahedronFacePinch";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(Module, "The four-face pinch of the actual tetrahedron boundary.", "tetrahedron-face-pinch", []),
        H("The four-face pinch of the actual tetrahedron boundary"),
        Blocks(
            Node("pinch", "pinch", "Pinching the edges",
                "The four original triangular charts cover the boundary. On intersections the " +
                "square quotients agree at the basepoint, so the maps descend along the " +
                "finite compact cover.",
                DescribeRole.Definition),
            Node("pinch-face", "pinch_apply_face", "Evaluation on one face",
                "An ordered triangle chart followed by the pinch evaluates the square " +
                "quotient in its own wedge summand.",
                DescribeRole.Theorem),
            Node("attaching-factor", "attaching_eq_pinch", "Factorization of the attaching map",
                "The transported attaching map equals the pinch followed by the map that " +
                "retains surviving triangle charts and sends collapsed faces to the " +
                "basepoint.",
                DescribeRole.Theorem),
            Node("face-loop", "faceLoop_apply", "Square loops on the original faces",
                "Pulling the attaching map back along an ordered closed face chart gives " +
                "the square loop used in the strip subdivision.",
                DescribeRole.Theorem),
            Node("strip-class", "fourFaceStrips_class", "The alternating strip class",
                "The four strip patches use the order induced by deleting a tetrahedron " +
                "vertex. Reflection of coordinate zero on the odd patches gives the " +
                "alternating product of the four face classes.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

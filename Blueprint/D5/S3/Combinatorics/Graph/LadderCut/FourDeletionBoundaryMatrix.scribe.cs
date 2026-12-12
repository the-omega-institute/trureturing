using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionBoundaryMatrixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The relative ordered boundary of a four-deletion ladder complex has an integral identity-block form.",
        H("The ordered four-deletion boundary matrix"),
        Blocks(
            Node("faces", "orderedFaceCoordinates", "Ordered face coordinates",
                "The ordered three-chains have one unit generator per four-vertex face.",
                DescribeRole.Definition),
            Node("triangles", "survivingTriangleCoordinates", "Surviving triangle coordinates",
                "Restrict the ordered triangle coordinates to the triangles outside the tree-triangle subcomplex. This descends to the quotient by the span of its triangle generators. The inverse sends each coordinate vector to the class of its ordered triangle.",
                DescribeRole.Definition),
            Node("entries", "projectedBoundaryMatrix_apply", "Signed deletion entries",
                "In a four-face column, a surviving row obtained by deleting vertex j in increasing order has coefficient minus one to the power j, starting at j equal to zero. Different vertices give distinct deleted faces. Rows outside the deleted faces have coefficient zero.",
                DescribeRole.Theorem),
            Node("deletion", "projectedBoundaryMatrix_deleted", "A surviving deletion",
                "The coefficient at a surviving deleted face is the single signed term for that vertex.",
                DescribeRole.Theorem),
            Node("cokernel", "projectedCokernelEquiv", "Cokernel of the projected boundary",
                "The third isomorphism theorem identifies the cokernel of the projected boundary with the quotient by the sum of the triangle span and the original boundary range.",
                DescribeRole.Definition),
            Node("blocks", "fourDeletionProjectedNormalForm", "Integral block form",
                "The odd seam has zero cokernel and the even seam has cokernel isomorphic to the integers. Integral splitting in the four-face and surviving triangle bases gives invertible row and column changes to an identity block. The remaining zero rows number zero on the odd seam and one on the even seam.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string title, string text,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create("four-deletion-boundary-matrix-" + id),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}

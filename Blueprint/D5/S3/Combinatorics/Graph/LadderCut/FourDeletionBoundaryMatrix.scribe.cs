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
                "Put t = 0 for the circular seam, which preserves the physical rails, and t = 1 for the Möbius seam, which exchanges them at the wrap. The ladder is bipartite exactly when n + t is even. The odd case has zero cokernel and the even case has cokernel isomorphic to the integers. Integral splitting in the four-face and surviving triangle bases gives invertible row and column changes to an identity block. The remaining zero rows number zero in the odd case and one in the even case.",
                DescribeRole.Theorem),
            Node("facets", "fourDeletionFacetCount", "Count of cut facets",
                "The complement of a four-face is a disconnected set of size k = 2n − 4. The remaining complements are the connected sets counted by c_k in equation (1.1) of Agarwal, Basak, Dubey and Ghosh, arXiv:2612.16996v1.",
                DescribeRole.Theorem),
            Node("row-count", "fourDeletionSurvivingTriangleCount", "Count of surviving rows",
                "The complement of a triangle face has size k + 1 and contains a disconnected k-set. For this size, all single-vertex deletions are connected exactly when the complement is 2-connected. The triangle count is therefore choose(2n, 3) minus b_(k+1). Removing choose(2n − 1, 2) ordered tree triangles leaves choose(2n − 1, 3) minus b_(k+1) rows.",
                DescribeRole.Theorem),
            Node("beta", "fourDeletionFacetSubSurvivingTriangle_eq_beta", "Difference of column and row counts",
                "Pascal's identity and binomial symmetry give choose(2n − 1, k − 1) minus c_k plus b_(k+1) for the signed difference between the cut-facet count and the surviving-row count. This is the paper's beta for either seam.",
                DescribeRole.Theorem),
            Node("block-counts", "fourDeletionProjectedBlockCounts", "Sizes of the zero and identity blocks",
                "Write delta for the zero-row count, which is one on the bipartite seam and zero on the other seam. The identity block has size equal to the surviving-row count minus delta. The zero-column count equals the paper's beta plus delta.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string title, string text,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create("four-deletion-boundary-matrix-" + id),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}

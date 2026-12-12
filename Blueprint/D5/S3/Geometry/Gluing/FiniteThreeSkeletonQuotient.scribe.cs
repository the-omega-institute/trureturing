using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class FiniteThreeSkeletonQuotientDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/FiniteThreeSkeletonQuotient";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            Module,
            "The quotient of a finite three-dimensional complex by a subcomplex of its two-skeleton.",
            "finite-three-skeleton-quotient",
            []),
        H("Simultaneous tetrahedron attachments"),
        Blocks(
            Node("cell-boundary", "mem_boundary", "The boundary faces",
                "The boundary of each tetrahedron consists of the nonempty proper subsets of " +
                "its four vertices. The cell and its boundary use the original vertex labels.",
                DescribeRole.Theorem),
            Node("surviving-face", "attaching_triangle", "A surviving triangular face",
                "On any three-vertex face outside B, the attaching map agrees with the original " +
                "triangle chart followed by the two-skeleton quotient map.",
                DescribeRole.Theorem),
            Node("collapsed-face", "attaching_collapsed", "A collapsed triangular face",
                "When the three-vertex face belongs to B, every point on that face maps to the " +
                "common class of the collapsed subcomplex.",
                DescribeRole.Theorem),
            Node("pushout", "isPushout", "The quotient pushout",
                "Assume each face of K has at most four vertices and B lies in the two-skeleton. " +
                "The two-skeleton and the tetrahedron charts form a finite closed cover. " +
                "Distinct tetrahedra meet only in the two-skeleton, and all collapsed points " +
                "also lie there. Compatible maps on the quotient two-skeleton and the " +
                "tetrahedra therefore descend uniquely through the ambient quotient.",
                DescribeRole.Theorem),
            Node("homeomorphism", "homeomorph", "The canonical homeomorphism",
                "The ambient quotient is homeomorphic to the simultaneous attachment of the " +
                "tetrahedra along their boundaries to the quotient two-skeleton. The " +
                "homeomorphism intertwines both the base map and the tetrahedron charts.",
                DescribeRole.Definition),
            Node("surviving-wedge-face", "wedge_attaching_triangle", "Evaluation on a wedge factor",
                "When the two-skeleton quotient is presented by its wedge of triangle spheres, " +
                "each surviving face uses the corresponding sphere chart and wedge inclusion.",
                DescribeRole.Theorem),
            Node("collapsed-wedge-face", "wedge_attaching_collapsed", "Evaluation at the basepoint",
                "In the wedge presentation, every face belonging to B maps to the wedge basepoint.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

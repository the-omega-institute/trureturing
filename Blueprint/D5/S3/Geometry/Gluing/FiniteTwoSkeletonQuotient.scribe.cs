using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class FiniteTwoSkeletonQuotientDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/FiniteTwoSkeletonQuotient";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            Module,
            "A two-skeleton modulo a subcomplex containing its edges and vertices.",
            "finite-two-skeleton-quotient",
            []),
        H("The two-skeleton quotient"),
        Blocks(
            Node("two-skeleton", "twoSkeleton", "The two-skeleton",
                "Keep the nonempty faces of cardinality at most three on the original labels.",
                DescribeRole.Definition),
            Node("core", "core", "The collapsed subspace",
                "Intersect the realization of B with the coordinate realization of the two-skeleton of K.",
                DescribeRole.Definition),
            Node("chart-evaluation", "EvaluatesOnCharts", "Evaluation in the triangle charts",
                "A point in the core maps to the wedge basepoint. On each triangle outside B, " +
                "the homeomorphism is the sphere chart followed by the corresponding wedge inclusion. " +
                "The sphere chart first collapses the triangle boundary, then uses the ambient simplex " +
                "boundary homeomorphism and reindexes the sphere to three Euclidean coordinates.",
                DescribeRole.Definition),
            Node("wedge-homeomorphism", "exists_homeomorph", "The finite wedge of triangle spheres",
                "Suppose K has a vertex and B contains all its edges and vertices. A triangle outside B " +
                "meets the core exactly on its boundary, since a nonempty barycentric support lies in " +
                "every face containing the point. Distinct triangles meet only along the core, and the " +
                "core and surviving triangles cover the two-skeleton. The finite attachment quotient " +
                "then identifies the collapse with the wedge of standard two-spheres, with one factor " +
                "for each triangle of K outside B.",
                DescribeRole.Theorem),
            Node("vertex-criterion", "exists_homeomorph_iff", "The vertex criterion",
                "Under the same edge and vertex containment, the wedge presentation exists exactly " +
                "when K has a vertex. The quotient is empty if K has no vertices. With vertices and " +
                "no surviving triangles the quotient is the one-point wedge.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}

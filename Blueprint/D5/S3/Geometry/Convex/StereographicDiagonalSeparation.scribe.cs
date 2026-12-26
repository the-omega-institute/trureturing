using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex;

internal sealed class StereographicDiagonalSeparationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Convex/StereographicDiagonalSeparation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two opposite pairs of a parallelogram have affinely separable inverse stereographic images exactly when the diagonal lengths differ.",
        H("Affine Separation of Inverse Stereographic Images"),
        Blocks(
            Describe.Lean(DescribeId.Create("stereographic-diagonal-separation"),
                DeclarationHandle.Create(Owner + "separates_iff_diagonal_sq_ne"),
                H("Strict separation of opposite pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let the four vectors lie in the orthogonal complement of a unit pole in a real inner product space. Assume the pairs a,d and b,c have the same midpoint. Feed twice each vector into the inverse stereographic projection. An ambient affine functional is strictly positive on the two images of a,d and nonpositive on the two images of b,c for some choice of functional exactly when the original squared distances of the pairs differ.")),
                    Paragraph(Text("Clear the positive stereographic denominator in each affine evaluation. The result consists of a constant, a linear form and a scalar multiple of the squared input norm. Equal diagonal lengths and the common midpoint give equal sums of the linear terms and equal sums of the squared norms. The two weighted sums would then have incompatible signs.")),
                    Paragraph(Text("If the diagonal lengths differ, the paired points sit at two different squared distances from the common midpoint. Choose a threshold between the squared distances. An affine functional on the sphere has this centered distance minus the threshold as its numerator. The sign is chosen to make the a,d pair positive. The construction also works when one opposite pair coincides."))),
                DescribeRole.Theorem))));
}

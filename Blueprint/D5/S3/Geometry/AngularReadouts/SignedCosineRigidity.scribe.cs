using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class SignedCosineRigidityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/AngularReadouts/SignedCosineRigidity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common squared cosine on signed sums has a quadratic test and an exact classification for dependent nonzero families.",
        H("Common squared cosine on signed sums"),
        Blocks(
            Describe.Lean(DescribeId.Create("signed-cosine-criterion"),
                DeclarationHandle.Create(Owner + "signed_cosine_iff"),
                H("The test with at most two negative signs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a nonzero reference and a real candidate squared cosine. For a finite vector family, having that squared cosine at every nonzero signed sum is equivalent to testing the all-positive choice and the choices with one or two negative signs. A zero signed sum imposes no squared-cosine test.")),
                    Paragraph(Text("The same condition is equivalent to vanishing of every off-diagonal entry of the cosine-deviation bilinear form on the family and vanishing of the sum of its diagonal entries. This form subtracts the candidate times the squared reference norm times the inner product from the product of the two reference inner products. A zero signed sum makes the associated quadratic form vanish automatically. The two-sign mixed difference isolates each off-diagonal entry, after which the all-positive test gives the diagonal sum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dependent-signed-cosine"),
                DeclarationHandle.Create(Owner + "dependent_common_iff"),
                H("Classification for dependent nonzero families"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a linearly dependent finite family of nonzero vectors, a common squared cosine exists exactly when all the vectors lie on one line through the origin or every vector is orthogonal to the nonzero reference.")),
                    Paragraph(Text("A nonzero coefficient in a dependence gives a family vector that is null for the cosine-deviation form. For a nonzero common cosine square, removing an appropriate multiple of this null vector makes each residual orthogonal to the reference. All diagonal entries then have the same nonpositive sign. Their sum can vanish only when every residual is zero. For a zero cosine square, the diagonal sum is a sum of squares of reference inner products, which gives orthogonality. Conversely, collinearity and orthogonality each supply a common cosine square."))),
                DescribeRole.Theorem)),
        []));
}

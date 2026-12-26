using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Orthogonality.QuaternionPlanes;

internal sealed class QuaternionPlaneClosureDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Hamilton coefficient pairing and ternary closure of subspaces of dimension at most two.",
        H("Ternary Closure of Quaternion Planes"),
        Blocks(
            Describe.Lean(DescribeId.Create("hamilton-coefficient-pairing"),
                DeclarationHandle.Create(Owner + "pairing"), H("Hamilton coefficient pairing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a commutative ring, pair two Hamilton quaternions by taking the real part of the conjugate of the first times the second."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hamilton-orthogonal-dimension"),
                DeclarationHandle.Create(Owner + "finrank_orthogonal"), H("Orthogonal dimension"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over any field, the orthogonal complement of a Hamilton quaternion subspace has dimension four minus the dimension of the subspace.")),
                    Paragraph(Text("The four coordinate quaternions detect the four coefficients, so the form is nondegenerate over every field. Apply the finite-dimensional orthogonal-complement formula."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hamilton-plane-ternary-closure"),
                DeclarationHandle.Create(Owner + "triple_mem_of_finrank_le_two"), H("Ternary closure"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every subspace of dimension at most two over a field, the product of three members with conjugation in the middle remains a member.")),
                    Paragraph(Text("Expand in two generators. Whenever adjacent slots repeat a generator, its norm square acts as a scalar. For a repeated outer slot, the real-part identity reduces the term to a linear combination of the two generators.")),
                    Paragraph(Text("In particular the common orthogonal complement of two independent quaternions is closed. In the rational case, multiplying the ternary product on the left by the conjugate of either orthogonal quaternion gives real part zero. Its norm square is the product of the four norm squares and is the sum of the squares of its three imaginary coordinates."))),
                DescribeRole.Theorem))));
}

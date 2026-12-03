using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class SchurQuadraticRangeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/HilbertOperators/SchurQuadraticRange";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two operator ranges determine the lower-bound and attainment conditions for Schur energy.",
        H("Bounded Schur energy and attainment"),
        Blocks(Describe.Lean(
            DescribeId.Create("bounded-and-attained-iff"),
            DeclarationHandle.Create(Owner + ".bounded_and_attained_iff"),
            H("Actual ranges for the two variational conditions"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let E and F be complete inner-product spaces over an RCLike scalar field, "
                    + "T a bounded linear map from E to F, and b a vector of E. For x in E, "
                    + "set q(x) equal to the squared norm of Tx minus twice the real part of "
                    + "the inner product of b with x. The range of q is bounded below exactly "
                    + "when b belongs to the actual range of the adjoint T*. The function attains "
                    + "a global minimum exactly when b belongs to the actual range of T*T.")),
                Paragraph(Text(
                    "A lower bound controls the real quadratic on each line. Its nonpositive "
                    + "discriminant bounds the real part of the linear term. Phase rotation gives "
                    + "the scalar modulus bound by a constant times the norm of Tx. The bounded "
                    + "functional extends to the closure of the range of T, and Riesz "
                    + "representation provides an adjoint preimage of b.")),
                Paragraph(Text(
                    "With b = T*y, the energy is the squared residual norm minus the squared norm "
                    + "of y. The normal equation characterizes attainment. In the positive-operator "
                    + "formulation take T to be the positive square root of the internal block C. "
                    + "The resulting ranges are those of the square root and of C, respectively. "
                    + "The theorem supports infinite-dimensional blocks with nonclosed range."))),
            DescribeRole.Theorem))));
}

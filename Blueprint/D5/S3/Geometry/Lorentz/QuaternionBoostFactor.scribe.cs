using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class QuaternionBoostFactorDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Lorentz/QuaternionBoostFactor";

    private static DocumentBlock Entry(
        string id, string name, string title, string statement, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered quaternion filtering separates the polar parameter from the outgoing parameter.",
        H("Ordered quaternion filter factorization"),
        Blocks(
            Entry("filter", "filter", "Unnormalized quaternion filter",
                "For quaternions axis, w and q, the filter maps q to q − w q axis.",
                DescribeRole.Definition),
            Entry("ordered-factors", "ordered_factors", "Polar factorization",
                "When axis squared equals −1 and c = 1 − w₁ w₂ is nonzero, applying the w₂ filter " +
                "and then the w₁ filter equals applying the c⁻¹(w₁+w₂) filter followed by left " +
                "multiplication by c.", DescribeRole.Theorem),
            Entry("ordered-norm-balance", "ordered_norm_balance", "Squared-norm balance",
                "For pure imaginary w₁ and w₂, the squared norm of 1 − w₁ w₂ minus the squared " +
                "norm of w₁+w₂ equals the product of the individual squared-norm deficits.",
                DescribeRole.Theorem),
            Entry("ordered-polar-factor", "ordered_polar_factor", "Strict polar parameter",
                "For pure imaginary inputs with both squared norms below one, c is nonzero and " +
                "the polar parameter m = c⁻¹(w₁+w₂) is pure imaginary with squared norm below one. " +
                "The squared norm of c times the deficit of m equals the product of the input deficits.",
                DescribeRole.Theorem),
            Entry("outgoing-half-velocity", "outgoing_half_velocity", "Conjugated parameter",
                "For nonzero c = 1 − w₁ w₂, conjugating c⁻¹(w₁+w₂) by c yields (w₁+w₂)c⁻¹.",
                DescribeRole.Theorem),
            Entry("ordered-outgoing-factor", "ordered_outgoing_factor", "Outgoing factorization",
                "When axis squared equals −1 and c = 1 − w₁ w₂ is nonzero, the same ordered " +
                "composition equals left multiplication by c followed by the (w₁+w₂)c⁻¹ filter.",
                DescribeRole.Theorem))));
}

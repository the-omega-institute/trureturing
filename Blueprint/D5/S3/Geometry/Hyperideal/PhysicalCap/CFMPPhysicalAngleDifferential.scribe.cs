using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPPhysicalAngleDifferentialDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stable true-face hyperideal angle numerator identities.",
        H("Stable true-face hyperideal angle numerator identities"), Blocks(
            Describe.Lean(DescribeId.Create("physical-angle-adjacent-numerator-factors"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.adjacent_numerator_factors"),
                H("Factor all four adjacent angle numerators"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each adjacent numerator factors through the same target-edge vanishing factor. These are identities in the six true face-order raw cosh variables."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-angle-sinh-gram-cancellation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.sinh_gram_cancellation"),
                H("Cancel the positive target sinh in the Gram denominator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact ordinary-domain Gram identity factors the angle denominator into a nonnegative target sinh and the Gram square root. The stated hypotheses supply the signs needed for square-root factorization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-angle-stable-adjacent-numerators"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalAngleDifferential.normalized_adjacent_factors"),
                H("Normalize the four adjacent angle numerators with stable factors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The adjacent factors are divided by positive face determinants and the Gram square root, without subtraction of nearly equal raw numerators. This algebraic normalization is not a differentiability theorem or a native interval certificate."))), DescribeRole.Theorem))));
}

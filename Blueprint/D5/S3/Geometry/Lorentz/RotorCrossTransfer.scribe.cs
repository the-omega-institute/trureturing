using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class RotorCrossTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An equal-endpoint planar rotor and its conserving bond have a sharp quartic estimate for the finite-size factor.",
        H("Finite-size rotor cross transfer"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rotor-cross-transfer-sharp"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/RotorCrossTransfer.formFactor_sharp"),
                H("Sharp quartic upper error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Average the squared sine of twice the angle times the sum of a cosine and a sinc. The two arguments are the same projected dimensionless wave number. The cosine is the endpoint term and the sinc is the average across the rod. This factor multiplies the leading far-zone cross response, which also contains a separate inclination factor.")),
                    Paragraph(Text("For every real wave number, subtract the leading constant and add the quadratic correction. The resulting residual lies between zero and the fourth power divided by 128. Any coefficient that bounds that residual by the coefficient times the fourth power for every real wave number is at least 1/128.")),
                    Paragraph(Text("The proof integrates the cosine Taylor bounds for the rod and computes four weighted angular moments. The sixth-order lower bound constructs a small nonzero wave number that violates every smaller quartic coefficient."))),
                DescribeRole.Theorem)), []));
}

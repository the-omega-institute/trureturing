using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class WalshVarianceEqualityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/WalshVarianceEquality";
    private const string Digest = "Equality in the four-mode Walsh variance bound fixes the posterior score products.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Equality in the Walsh variance bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("walsh-variance-equality"),
                DeclarationHandle.Create(Gid + ".walsh_variance_equality"),
                H("The equality vectors fix both score squares and their product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write u, y, z, v for the real coordinates of the constant mode, the two "
                        + "Walsh signs, and their product. Their squared norm is at most one. "
                        + "The sharp variance envelope is (16v²+40(y²+z²))/9.")),
                    Paragraph(Text(
                        "Vanishing of the nonnegative terms gives the constant axis or a unit "
                        + "vector with squared coordinates (3/4,1/12,1/12,1/12) and uv=3yz. "
                        + "Either case gives equality. The norm constraint is needed. "
                        + "For example, u=√(10/9), y=1 and z=v=0 attain the envelope "
                        + "outside the unit ball.")),
                    Paragraph(Text(
                        "On this equality set the squared expectations of both signs are 16v²/3. "
                        + "Their product is 16uv/9. Averaging over the equality vectors "
                        + "gives the second moments of the two expectations. In the fixed-record "
                        + "model their means vanish, so these moments are the variances "
                        + "and covariance."))),
                DescribeRole.Theorem))));
}

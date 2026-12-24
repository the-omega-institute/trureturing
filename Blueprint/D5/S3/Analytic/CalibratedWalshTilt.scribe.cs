using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class CalibratedWalshTiltDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/CalibratedWalshTilt";
    private const string Digest = "Every symmetric detector angle has a unique stationary Walsh rotation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Unique stationary setting for the symmetric Walsh detector"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("unique-calibrated-walsh-tilt"),
                DeclarationHandle.Create(Gid + ".unique_calibrated_walsh_tilt"),
                H("Every calibrated detector dot product fixes the rotation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Shift the physical rotation t by one, giving x in [0,2/3]. "
                        + "The stationary contributions N and D for the difference and sum "
                        + "directions give the calibrated dot product (N−D)/(N+D). "
                        + "The denominator is positive on the entire interval.")),
                    Paragraph(Text(
                        "The quotient derivative has an explicit polynomial certificate. "
                        + "Its numerator has a positive constant term and otherwise consists of "
                        + "nonnegative powers and a positive multiple of x⁹(8−x). "
                        + "This proves strict increase on the closed interval.")),
                    Paragraph(Text(
                        "The endpoint dot products are zero and one, so continuity gives a "
                        + "setting for every physical c. Strict increase gives uniqueness. "
                        + "The equivalent balance equation is (1+c)D=(1−c)N. "
                        + "The restriction on c is necessary because the angle map covers "
                        + "exactly the unit interval on the physical rotation domain."))),
                DescribeRole.Theorem))));
}
